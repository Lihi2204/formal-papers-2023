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

public import PaperLib.Topology.Instances.CantorSpace
public import Papers.arxiv_2303_12349.Defs

/-!
# Approximation of Attractors by the Hutchinson Shadowing Property

Uniform Hausdorff convergence to whole-space attractors under equicontinuous Hutchinson operators,
finite-horizon pseudo-orbit shadowing for uniformly continuous self-maps, pseudo-orbit tail
approximation and the shadowing property of the Hutchinson operator (Theorem B and Section 3), and
the Cantor-space prepend IFS versus one-sided shift example from Aliasghar Sarizadeh,
*Attractor for minimal iterated function systems* (`arXiv:2303.12349v1`, *Collectanea Mathematica*,
DOI `10.1007/s13348-023-00422-8`).

## Main declarations

- `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_top_lt_of_isIFSAttractor`:
  uniform Hausdorff convergence $d_{\mathrm{H}}(F^{[i]}(Y), X) < \eta$ over all
  $Y \in \mathcal{K}(X)$ when $X$ is an attractor and $\{F^{[n]}\}_{n \in \mathbb{N}}$ is
  equicontinuous.
- `Papers.arxiv_2303_12349.exists_finite_horizon_shadowing_of_uniformContinuous`:
  finite-horizon $\eta$-shadowing of $\delta$-pseudo-orbits of length $n$ by orbits starting
  within $\gamma$ of the initial point for any uniformly continuous map on a pseudometric space.
- `Papers.arxiv_2303_12349.exists_delta_pseudoOrbit_tail_dist_top_lt`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_of_isIFSAttractor_top`,
  `Papers.arxiv_2303_12349.exists_delta_forall_pseudoOrbit_exists_dist_lt_of_isIFSAttractor_top`:
  tail approximation $d_{\mathrm{H}}(X, X_i) < \varepsilon / 2$ of $\delta$-pseudo-orbits and the
  shadowing property of `Dynamics.hutchinsonOp` when $X$ is an attractor and $F$ is equicontinuous.
- `Papers.arxiv_2303_12349.cantorBoolMetricSpace`, `Papers.arxiv_2303_12349.cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isContractingSimilarity_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isHyperbolicIFSWith_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.attractor_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_cantorPrependIFS_top`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isEquicontinuousIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.not_isSensitiveIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.shift_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.map_shift_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.singleton_notMem_range_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isIFSSensitivePt_cantorShift`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_cantorShift`: the dyadic Cantor-space prepend IFS on
  $\Sigma_2^+ = (\mathbb{N} \to \mathrm{Bool})$, its equicontinuous Hutchinson operator with
  whole-space attractor and shadowing property, left-invertibility under the induced hyperspace
  shift map, non-surjectivity onto singletons, and sensitivity of the one-sided shift cascade.

## Source correspondence

- Section 3, lines 512–515:
  `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_top_lt_of_isIFSAttractor`.
- Section 3, lines 517–521 (`\cite{zac}` Theorem 5):
  `Papers.arxiv_2303_12349.exists_finite_horizon_shadowing_of_uniformContinuous`.
- Section 1, Theorem B (`\label{shadowing}`, lines 234–239) & Section 3, lines 523–540
  (Eq. `\label{xxi}`): `Papers.arxiv_2303_12349.exists_delta_pseudoOrbit_tail_dist_top_lt`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_of_isIFSAttractor_top`,
  `Papers.arxiv_2303_12349.exists_delta_forall_pseudoOrbit_exists_dist_lt_of_isIFSAttractor_top`.
- Section 3, Example 3.1, lines 544–552: `Papers.arxiv_2303_12349.cantorBoolMetricSpace`,
  `Papers.arxiv_2303_12349.cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isContractingSimilarity_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isHyperbolicIFSWith_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.attractor_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_cantorPrependIFS_top`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.isEquicontinuousIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.not_isSensitiveIFS_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.shift_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.map_shift_hutchinsonOp_cantorPrependIFS`,
  `Papers.arxiv_2303_12349.singleton_notMem_range_hutchinsonOp_cantorPrependIFS`,
  `PiNat.dense_shiftPeriodicSet`, `Papers.arxiv_2303_12349.isIFSSensitivePt_cantorShift`,
  `Papers.arxiv_2303_12349.isSensitiveIFS_cantorShift`.

## Formalization notes

- Section 3, Example 3.1, lines 549–550 (`arXiv:2303.12349v1`): each generator $\phi_j$ on
  $\Sigma_2^+$ admits the one-sided shift $\sigma$ as a left inverse
  (`Papers.arxiv_2303_12349.shift_cantorPrependIFS`) and the induced hyperspace map $2^\sigma$
  satisfies $2^\sigma(F(A)) = A$
  (`Papers.arxiv_2303_12349.map_shift_hutchinsonOp_cantorPrependIFS`), whereas the hyperspace
  Hutchinson operator $F : \mathcal{K}(\Sigma_2^+) \to \mathcal{K}(\Sigma_2^+)$ is not literally
  invertible because singletons do not belong to its range
  (`Papers.arxiv_2303_12349.singleton_notMem_range_hutchinsonOp_cantorPrependIFS`).
-/

public section

namespace Papers.arxiv_2303_12349

open Set Filter TopologicalSpace Metric Dynamics PaperLib.Dynamics
open scoped NNReal Topology

/-! ### 1. Uniform Hutchinson convergence and finite-horizon shadowing -/

section UniformConvergenceAndFiniteShadowing

private lemma dist_singleton_nonemptyCompacts {X : Type*} [MetricSpace X] (x y : X) :
    dist ({x} : NonemptyCompacts X) ({y} : NonemptyCompacts X) = dist x y := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton,
    NonemptyCompacts.coe_singleton, hausdorffDist_singleton]

section CompactHyperspace
variable {ι X : Type*}

/-- On a nonempty compact metric space $X$, if the whole space `⊤ : NonemptyCompacts X` is an
attractor of the IFS $w$ and the iterate family $\{F^{[n]}\}_{n \in \mathbb{N}}$ of
`Dynamics.hutchinsonOp` is equicontinuous on `NonemptyCompacts X`, then $F^{[i]}(Y)$ converges to
`⊤` uniformly over all $Y \in \mathcal{K}(X)$. -/
theorem exists_forall_dist_iterate_hutchinsonOp_top_lt_of_isIFSAttractor
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hattr : IsIFSAttractor w hw (⊤ : NonemptyCompacts X))
    (heq : Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ Y : NonemptyCompacts X, ∀ i ≥ N,
      dist ((hutchinsonOp w hw)^[i] Y) (⊤ : NonemptyCompacts X) < η := by
  classical
  let F := hutchinsonOp w hw
  have hhalf : 0 < η / 2 := half_pos hη
  have hex_δ : ∀ x : X, ∃ δ > 0, ∀ y : X, dist y x < δ →
      ∀ i : ℕ, dist (F^[i] {x}) (F^[i] {y}) < η / 2 := fun x ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.equicontinuousAt_iff.mp (heq {x}) (η / 2) hhalf
    refine ⟨δ, hδ, fun y hy i ↦ hball {y} ?_ i⟩
    rwa [dist_singleton_nonemptyCompacts]
  choose δ hδ_pos hδ_lt using hex_δ
  have hex_N : ∀ x : X, ∃ N : ℕ, ∀ i ≥ N,
      dist (F^[i] {x}) (⊤ : NonemptyCompacts X) < η / 2 := fun x ↦
    Metric.tendsto_atTop.mp (hattr.tendsto {x}) (η / 2) hhalf
  choose Nx hNx using hex_N
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (δ x) := fun y _ ↦
    mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hδ_pos y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (δ x))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine ⟨s.sup Nx, fun Y i hi ↦ ?_⟩
  obtain ⟨y, hyY⟩ := Y.nonempty
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  have hi_x : Nx x ≤ i := le_trans (Finset.le_sup (f := Nx) hxs) hi
  have hsingle_le : ({y} : NonemptyCompacts X) ≤ Y := singleton_subset_iff.mpr hyY
  have hiter_le : F^[i] {y} ≤ F^[i] Y := ((mono_hutchinsonOp w hw).iterate i) hsingle_le
  calc dist (F^[i] Y) (⊤ : NonemptyCompacts X)
      ≤ dist (F^[i] {y}) (⊤ : NonemptyCompacts X) := dist_top_le_of_le hiter_le
    _ ≤ dist (F^[i] {x}) (F^[i] {y}) + dist (F^[i] {x}) (⊤ : NonemptyCompacts X) :=
        dist_triangle_left _ _ _
    _ < η / 2 + η / 2 := add_lt_add (hδ_lt x y (Metric.mem_ball.mp hyx) i) (hNx x i hi_x)
    _ = η := add_halves η

end CompactHyperspace

/-- Finite-horizon shadowing for a uniformly continuous self-map $T$ on a pseudometric space $M$:
for every horizon $n \in \mathbb{N}$ and accuracy $\eta > 0$, there exist $\delta > 0$ and
$\gamma > 0$ such that every finite $\delta$-pseudo-orbit $\xi_0, \dots, \xi_n$ is $\eta$-shadowed
on $\{0, \dots, n\}$ by the forward orbit of every initial point $Y$ with
$\mathrm{dist}(Y, \xi_0) < \gamma$. -/
theorem exists_finite_horizon_shadowing_of_uniformContinuous {M : Type*} [PseudoMetricSpace M]
    {T : M → M} (hT : UniformContinuous T) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ γ > 0, ∀ ξ : ℕ → M, (∀ m < n, dist (T (ξ m)) (ξ (m + 1)) < δ) →
      ∀ Y : M, dist Y (ξ 0) < γ → ∀ j ≤ n, dist (T^[j] Y) (ξ j) < η := by
  induction n generalizing η with
  | zero =>
    refine ⟨η, hη, η, hη, fun ξ _ Y hY j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa only [Function.iterate_zero_apply] using hY
  | succ n ih =>
    obtain ⟨α, hα, hTα⟩ := Metric.uniformContinuous_iff.mp hT (η / 2) (half_pos hη)
    obtain ⟨δ₀, hδ₀, γ₀, hγ₀, hshad⟩ := ih (lt_min hη hα)
    refine ⟨min δ₀ (η / 2), lt_min hδ₀ (half_pos hη), γ₀, hγ₀, fun ξ hξ Y hY j hj ↦ ?_⟩
    have hprev : ∀ k ≤ n, dist (T^[k] Y) (ξ k) < min η α :=
      hshad ξ (fun m hm ↦ (hξ m (Nat.lt_succ_of_lt hm)).trans_le (min_le_left _ _)) Y hY
    rcases Nat.le_succ_iff.mp hj with hjn | rfl
    · exact (hprev j hjn).trans_le (min_le_left _ _)
    · rw [Function.iterate_succ_apply']
      have hn_α : dist (T^[n] Y) (ξ n) < α := (hprev n le_rfl).trans_le (min_le_right _ _)
      have hstep : dist (T (ξ n)) (ξ (n + 1)) < η / 2 :=
        (hξ n (Nat.lt_succ_self n)).trans_le (min_le_right _ _)
      calc dist (T (T^[n] Y)) (ξ (n + 1))
          ≤ dist (T (T^[n] Y)) (T (ξ n)) + dist (T (ξ n)) (ξ (n + 1)) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add (hTα hn_α) hstep
        _ = η := add_halves η

end UniformConvergenceAndFiniteShadowing

/-! ### 2. Pseudo-orbit tail approximation and Hutchinson shadowing -/

section HutchinsonShadowing
variable {ι X : Type*}

/-- If `⊤ : NonemptyCompacts X` is an attractor of $w$ on a nonempty compact metric space $X$ and
the Hutchinson iterate family $\{F^{[n]}\}_{n \in \mathbb{N}}$ is equicontinuous, then for every
$\varepsilon > 0$ there exist $N \in \mathbb{N}$ and $\delta > 0$ such that every
$\delta$-pseudo-orbit $\xi$ of `Dynamics.hutchinsonOp` satisfies
$d_{\mathrm{H}}(\top, \xi_i) < \varepsilon / 2$ for all $i \ge N$ and is $\varepsilon$-shadowed by
the exact orbit starting at $\xi_0$. -/
theorem exists_delta_pseudoOrbit_tail_dist_top_lt
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hattr : IsIFSAttractor w hw (⊤ : NonemptyCompacts X))
    (heq : Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ ξ : ℕ → NonemptyCompacts X,
      IsDeltaPseudoOrbit (hutchinsonOp w hw) δ ξ →
      (∀ i ≥ N, dist (⊤ : NonemptyCompacts X) (ξ i) < ε / 2) ∧
        (∀ i : ℕ, dist ((hutchinsonOp w hw)^[i] (ξ 0)) (ξ i) < ε) := by
  let F := hutchinsonOp w hw
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ :=
    exists_forall_dist_iterate_hutchinsonOp_top_lt_of_isIFSAttractor hw hattr heq hε4
  obtain ⟨δ, hδ, γ, hγ, hfin⟩ :=
    exists_finite_horizon_shadowing_of_uniformContinuous (uniformContinuous_hutchinsonOp w hw)
      (N + 1) hε4
  refine ⟨N, δ, hδ, fun ξ hξ ↦ ?_⟩
  have hξ_step : ∀ j : ℕ, dist (F (ξ j)) (ξ (j + 1)) < δ := isDeltaPseudoOrbit_iff.mp hξ
  have htail : ∀ i ≥ N, dist (⊤ : NonemptyCompacts X) (ξ i) < ε / 2 := fun i hi ↦ by
    let ζ : ℕ → NonemptyCompacts X := fun m ↦ ξ (i - N + m)
    have hζ : ∀ m < N + 1, dist (F (ζ m)) (ζ (m + 1)) < δ := fun m _ ↦ by
      simpa only [ζ, Nat.add_assoc] using hξ_step (i - N + m)
    have hζ0 : dist (ξ (i - N)) (ζ 0) < γ := by
      simpa only [ζ, Nat.add_zero, dist_self] using hγ
    have hshad_N : dist (F^[N] (ξ (i - N))) (ξ i) < ε / 4 := by
      simpa only [ζ, Nat.sub_add_cancel hi] using
        hfin ζ hζ (ξ (i - N)) hζ0 N (Nat.le_succ N)
    have htop_N : dist (F^[N] (ξ (i - N))) (⊤ : NonemptyCompacts X) < ε / 4 :=
      hN (ξ (i - N)) N le_rfl
    calc dist (⊤ : NonemptyCompacts X) (ξ i)
        ≤ dist (F^[N] (ξ (i - N))) (⊤ : NonemptyCompacts X) +
            dist (F^[N] (ξ (i - N))) (ξ i) := dist_triangle_left _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add htop_N hshad_N
      _ = ε / 2 := by ring
  refine ⟨htail, fun i ↦ ?_⟩
  rcases le_total i N with hi | hi
  · have h0 : dist (ξ 0) (ξ 0) < γ := by simpa only [dist_self] using hγ
    have hlt := hfin ξ (fun m _ ↦ hξ_step m) (ξ 0) h0 i (hi.trans (Nat.le_succ N))
    linarith
  · calc dist (F^[i] (ξ 0)) (ξ i)
        ≤ dist (F^[i] (ξ 0)) (⊤ : NonemptyCompacts X) +
            dist (⊤ : NonemptyCompacts X) (ξ i) := dist_triangle _ _ _
      _ < ε / 4 + ε / 2 := add_lt_add (hN (ξ 0) i hi) (htail i hi)
      _ < ε := by linarith

/-- On a nonempty compact metric space $X$, if the whole space `⊤ : NonemptyCompacts X` is an
attractor of the finite continuous IFS $w$ and the Hutchinson iterate family
$\{F^{[n]}\}_{n \in \mathbb{N}}$ is equicontinuous on `NonemptyCompacts X`, then the Hutchinson
operator `Dynamics.hutchinsonOp` has the shadowing property. -/
theorem hasShadowing_hutchinsonOp_of_isIFSAttractor_top
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hattr : IsIFSAttractor w hw (⊤ : NonemptyCompacts X))
    (heq : Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n])) :
    HasShadowing (hutchinsonOp w hw) := by
  rw [hasShadowing_iff]
  intro ε hε
  obtain ⟨_, δ, hδ, hshad⟩ := exists_delta_pseudoOrbit_tail_dist_top_lt hw hattr heq hε
  exact ⟨δ, hδ, fun ξ hξ ↦ ⟨ξ 0, (hshad ξ hξ).2⟩⟩

/-- Symmetric Hausdorff pseudo-orbit tracing formulation of shadowing for `Dynamics.hutchinsonOp`
when `⊤ : NonemptyCompacts X` is an attractor and $\{F^{[n]}\}_{n \in \mathbb{N}}$ is
equicontinuous. -/
theorem exists_delta_forall_pseudoOrbit_exists_dist_lt_of_isIFSAttractor_top
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hattr : IsIFSAttractor w hw (⊤ : NonemptyCompacts X))
    (heq : Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℕ → NonemptyCompacts X,
      (∀ j : ℕ, dist (ξ (j + 1)) (hutchinsonOp w hw (ξ j)) < δ) →
      ∃ Y : NonemptyCompacts X, ∀ j : ℕ, dist (ξ j) ((hutchinsonOp w hw)^[j] Y) < ε :=
  (hasShadowing_hutchinsonOp_iff w hw).mp
    (hasShadowing_hutchinsonOp_of_isIFSAttractor_top hw hattr heq) ε hε

end HutchinsonShadowing

/-! ### 3. Prepend IFS versus one-sided shift on Cantor space $\Sigma_2^+$ -/

section CantorPrependExample

/-- The dyadic ultrametric space structure on $\Sigma_2^+ = (\mathbb{N} \to \mathrm{Bool})$ with
distance $(1 / 2)^{\mathrm{firstDiff}(\eta, \omega)}$ for $\eta \ne \omega$, whose uniformity and
topology are definitionally equal to the product structures on `ℕ → Bool`. -/
@[expose, instance_reducible]
noncomputable def cantorBoolMetricSpace : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ rfl

lemma cantorBoolMetricSpace_def :
    cantorBoolMetricSpace = PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ rfl := rfl

attribute [local instance] cantorBoolMetricSpace

/-- The two-branch prepend IFS on $\Sigma_2^+ = (\mathbb{N} \to \mathrm{Bool})$, placing bit `b` at
coordinate `0` and `η n` at coordinate `n + 1`. -/
@[expose] def cantorPrependIFS (b : Bool) (η : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ Nat.casesOn n b η

lemma cantorPrependIFS_def (b : Bool) (η : ℕ → Bool) :
    cantorPrependIFS b η = fun n ↦ Nat.casesOn n b η := rfl

@[simp, grind =]
lemma cantorPrependIFS_zero (b : Bool) (η : ℕ → Bool) :
    cantorPrependIFS b η 0 = b := rfl

@[simp, grind =]
lemma cantorPrependIFS_succ (b : Bool) (η : ℕ → Bool) (n : ℕ) :
    cantorPrependIFS b η (n + 1) = η n := rfl

lemma cantorPrependIFS_eq_headTail (b : Bool) (η : ℕ → Bool) :
    cantorPrependIFS b η = PiNat.headTail (b, η) := by
  ext (_ | n) <;> rfl

/-- The one-sided shift `PiNat.shift` is a common left inverse to both branches of
`Papers.arxiv_2303_12349.cantorPrependIFS`. -/
@[simp, grind =]
theorem shift_cantorPrependIFS (b : Bool) (η : ℕ → Bool) :
    PiNat.shift (cantorPrependIFS b η) = η := by
  rw [cantorPrependIFS_eq_headTail, PiNat.shift_headTail]

/-- Each branch `cantorPrependIFS b` is a contracting similarity with ratio $1 / 2$ on
$(\mathbb{N} \to \mathrm{Bool}, d)$. -/
theorem isContractingSimilarity_cantorPrependIFS (b : Bool) :
    IsContractingSimilarity (1 / 2) (cantorPrependIFS b) := by
  rw [isContractingSimilarity_iff]
  refine ⟨by norm_num, by norm_num, fun η ω ↦ ?_⟩
  rcases eq_or_ne η ω with rfl | hne
  · simp
  · have hne_prep : cantorPrependIFS b η ≠ cantorPrependIFS b ω := fun h ↦
      hne (by simpa only [shift_cantorPrependIFS] using congr_arg PiNat.shift h)
    have hcyl : cantorPrependIFS b η ∈
        PiNat.cylinder (cantorPrependIFS b ω) (PiNat.firstDiff η ω + 1) := by
      rw [PiNat.mem_cylinder_iff]
      rintro (_ | m) hm
      · rfl
      · simpa only [cantorPrependIFS_succ] using
          PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_succ_lt_succ hm)
    have hle : PiNat.firstDiff η ω + 1 ≤
        PiNat.firstDiff (cantorPrependIFS b η) (cantorPrependIFS b ω) :=
      (PiNat.mem_cylinder_iff_le_firstDiff hne_prep _).mp hcyl
    have hge : PiNat.firstDiff (cantorPrependIFS b η) (cantorPrependIFS b ω) ≤
        PiNat.firstDiff η ω + 1 := by
      by_contra! hlt
      exact PiNat.apply_firstDiff_ne hne
        (by simpa only [cantorPrependIFS_succ] using PiNat.apply_eq_of_lt_firstDiff hlt)
    have hfd : PiNat.firstDiff (cantorPrependIFS b η) (cantorPrependIFS b ω) =
        PiNat.firstDiff η ω + 1 := le_antisymm hge hle
    rw [PiNat.dist_eq_of_ne hne_prep, PiNat.dist_eq_of_ne hne, hfd, pow_succ']

/-- The two-branch prepend IFS `Papers.arxiv_2303_12349.cantorPrependIFS` is hyperbolic with
contraction factor $1 / 2$. -/
theorem isHyperbolicIFSWith_cantorPrependIFS :
    IsHyperbolicIFSWith (1 / 2) cantorPrependIFS := by
  rw [isHyperbolicIFSWith_iff]
  refine ⟨by norm_num, fun b ↦ LipschitzWith.of_dist_le_mul fun η ω ↦ ?_⟩
  rw [(isContractingSimilarity_cantorPrependIFS b).dist_eq η ω]
  push_cast
  exact le_rfl

lemma continuous_cantorPrependIFS (b : Bool) : Continuous (cantorPrependIFS b) :=
  isHyperbolicIFSWith_cantorPrependIFS.continuous b

/-- The iterate family of the Hutchinson operator of
`Papers.arxiv_2303_12349.cantorPrependIFS` is equicontinuous on
`NonemptyCompacts (ℕ → Bool)`. -/
theorem equicontinuous_iterate_hutchinsonOp_cantorPrependIFS :
    Equicontinuous
      (fun n : ℕ ↦ (hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS)^[n]) := by
  intro K
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun L hLK n ↦ ?_⟩
  have hlip := (lipschitzWith_hutchinsonOp isHyperbolicIFSWith_cantorPrependIFS).iterate n
  have hpow_le : (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ≤ 1 := by
    push_cast
    exact pow_le_one₀ (by positivity) (by norm_num)
  calc dist ((hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS)^[n] K)
          ((hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS)^[n] L)
      ≤ (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * dist K L := hlip.dist_le_mul K L
    _ ≤ 1 * dist K L := mul_le_mul_of_nonneg_right hpow_le dist_nonneg
    _ = dist L K := by rw [one_mul, dist_comm]
    _ < ε := hLK

/-- The unique compact attractor of `Papers.arxiv_2303_12349.cantorPrependIFS` is the whole
Cantor space `⊤`. -/
theorem attractor_cantorPrependIFS :
    isHyperbolicIFSWith_cantorPrependIFS.isHyperbolicIFS.attractor =
      (⊤ : NonemptyCompacts (ℕ → Bool)) := by
  refine (eq_attractor_of_iUnion_image_eq isHyperbolicIFSWith_cantorPrependIFS.isHyperbolicIFS
    (B := ⊤) ?_).symm
  rw [NonemptyCompacts.coe_top]
  refine eq_univ_of_forall fun η ↦ mem_iUnion.mpr ⟨η 0, PiNat.shift η, mem_univ _, ?_⟩
  rw [cantorPrependIFS_eq_headTail, PiNat.headTail_zero_shift]

/-- The whole Cantor space `⊤ : NonemptyCompacts (ℕ → Bool)` is an IFS attractor of
`Papers.arxiv_2303_12349.cantorPrependIFS`. -/
theorem isIFSAttractor_cantorPrependIFS_top :
    IsIFSAttractor cantorPrependIFS continuous_cantorPrependIFS
      (⊤ : NonemptyCompacts (ℕ → Bool)) := by
  simpa only [attractor_cantorPrependIFS] using
    IsHyperbolicIFS.isIFSAttractor_attractor isHyperbolicIFSWith_cantorPrependIFS.isHyperbolicIFS

/-- The Hutchinson operator of `Papers.arxiv_2303_12349.cantorPrependIFS` has the shadowing
property on `NonemptyCompacts (ℕ → Bool)`. -/
theorem hasShadowing_hutchinsonOp_cantorPrependIFS :
    HasShadowing (hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS) :=
  hasShadowing_hutchinsonOp_of_isIFSAttractor_top continuous_cantorPrependIFS
    isIFSAttractor_cantorPrependIFS_top equicontinuous_iterate_hutchinsonOp_cantorPrependIFS

/-- `Papers.arxiv_2303_12349.cantorPrependIFS` is forward minimal on `ℕ → Bool`. -/
theorem isForwardMinimalIFS_cantorPrependIFS : IsForwardMinimalIFS cantorPrependIFS := by
  rw [isForwardMinimalIFS_iff]
  intro A hAne hAcl hAinv
  have hsub := attractor_subset_of_mapsTo isHyperbolicIFSWith_cantorPrependIFS.isHyperbolicIFS
    hAcl hAne (isIFSForwardInvariant_iff_forall_mapsTo.mp hAinv)
  rw [attractor_cantorPrependIFS, NonemptyCompacts.coe_top] at hsub
  exact eq_univ_of_univ_subset hsub

/-- `Papers.arxiv_2303_12349.cantorPrependIFS` is equicontinuous on `ℕ → Bool`. -/
theorem isEquicontinuousIFS_cantorPrependIFS : IsEquicontinuousIFS cantorPrependIFS := by
  have hstep : ∀ (k : ℕ) (φ : (ℕ → Bool) → (ℕ → Bool)),
      φ ∈ ifsStepSet cantorPrependIFS k → LipschitzWith 1 φ := by
    intro k
    induction k with
    | zero =>
      intro φ hφ
      rcases mem_ifsStepSet_zero_iff.mp hφ with rfl
      exact LipschitzWith.id
    | succ k ih =>
      intro φ hφ
      rcases mem_ifsStepSet_succ_iff.mp hφ with ⟨b, ψ, hψ, rfl⟩
      have hcomp := (isHyperbolicIFSWith_cantorPrependIFS.lipschitzWith b).comp (ih ψ hψ)
      exact hcomp.weaken (by norm_num)
  rw [isEquicontinuousIFS_iff]
  intro η
  rw [isIFSEquicontinuousPt_iff]
  refine fun ε hε ↦ ⟨ε, hε, fun ω hω φ hφ ↦ ?_⟩
  obtain ⟨k, _, hφk⟩ := mem_ifsSemigroup_iff.mp hφ
  calc dist (φ η) (φ ω)
      ≤ (1 : ℝ≥0) * dist η ω := (hstep k φ hφk).dist_le_mul η ω
    _ = dist ω η := by rw [NNReal.coe_one, one_mul, dist_comm]
    _ < ε := hω

/-- `Papers.arxiv_2303_12349.cantorPrependIFS` is not sensitive on `ℕ → Bool`. -/
theorem not_isSensitiveIFS_cantorPrependIFS : ¬ IsSensitiveIFS cantorPrependIFS :=
  not_isSensitiveIFS_of_exists_isIFSEquicontinuousPt
    ⟨fun _ ↦ false, isEquicontinuousIFS_cantorPrependIFS (fun _ ↦ false)⟩

/-- The induced hyperspace map of `PiNat.shift` is a left inverse to the Hutchinson operator of
`Papers.arxiv_2303_12349.cantorPrependIFS` on `NonemptyCompacts (ℕ → Bool)`. -/
theorem map_shift_hutchinsonOp_cantorPrependIFS (A : NonemptyCompacts (ℕ → Bool)) :
    (hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS A).map
      PiNat.shift PiNat.continuous_shift = A := by
  refine NonemptyCompacts.ext ?_
  rw [NonemptyCompacts.coe_map, coe_hutchinsonOp, image_iUnion]
  ext η
  simp only [mem_iUnion, image_image, shift_cantorPrependIFS, image_id', SetLike.mem_coe,
    exists_const]

/-- No singleton `{η}` in `NonemptyCompacts (ℕ → Bool)` belongs to the range of the Hutchinson
operator of `Papers.arxiv_2303_12349.cantorPrependIFS`, so the Hutchinson operator itself is
not surjective. -/
theorem singleton_notMem_range_hutchinsonOp_cantorPrependIFS (η : ℕ → Bool) :
    ({η} : NonemptyCompacts (ℕ → Bool)) ∉
      Set.range (hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS) := by
  rintro ⟨A, hA⟩
  obtain ⟨ω, hω⟩ := A.nonempty
  have hfalse : cantorPrependIFS false ω ∈ ({η} : NonemptyCompacts (ℕ → Bool)) := by
    rw [← hA]
    exact (mem_hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS A).mpr ⟨false, ω, hω, rfl⟩
  have htrue : cantorPrependIFS true ω ∈ ({η} : NonemptyCompacts (ℕ → Bool)) := by
    rw [← hA]
    exact (mem_hutchinsonOp cantorPrependIFS continuous_cantorPrependIFS A).mpr ⟨true, ω, hω, rfl⟩
  have hf_eq : cantorPrependIFS false ω = η := by
    rwa [← SetLike.mem_coe, NonemptyCompacts.coe_singleton, mem_singleton_iff] at hfalse
  have ht_eq : cantorPrependIFS true ω = η := by
    rwa [← SetLike.mem_coe, NonemptyCompacts.coe_singleton, mem_singleton_iff] at htrue
  have h0 : false = true := by
    calc false = cantorPrependIFS false ω 0 := rfl
      _ = η 0 := congr_fun hf_eq 0
      _ = cantorPrependIFS true ω 0 := (congr_fun ht_eq 0).symm
      _ = true := rfl
  exact Bool.false_ne_true h0

/-- Every point of $\Sigma_2^+ = (\mathbb{N} \to \mathrm{Bool})$ is a sensitive point of the
one-sided shift cascade `fun _ : Unit ↦ PiNat.shift`. -/
theorem isIFSSensitivePt_cantorShift (η : ℕ → Bool) :
    IsIFSSensitivePt (fun _ : Unit ↦ (PiNat.shift : (ℕ → Bool) → (ℕ → Bool))) η := by
  rw [isIFSSensitivePt_iff_exists_pos]
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := k + 1
  let ω : ℕ → Bool := Function.update η n (!η n)
  have hcyl : ω ∈ PiNat.cylinder η n := PiNat.update_mem_cylinder η n (!η n)
  have hdist_lt : dist ω η < δ :=
    (PiNat.mem_cylinder_iff_dist_le.mp hcyl).trans_lt
      ((pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)).trans hk)
  refine ⟨ω, hdist_lt, PiNat.shift^[n], iterate_mem_ifsSemigroup _ () (Nat.succ_pos k), ?_⟩
  have h0_ne : (PiNat.shift^[n] η) 0 ≠ (PiNat.shift^[n] ω) 0 := by
    simp only [PiNat.shift_iterate_apply, Nat.zero_add, ω, Function.update_self]
    cases η n <;> decide
  have hne : PiNat.shift^[n] η ≠ PiNat.shift^[n] ω := fun h ↦ h0_ne (congr_fun h 0)
  have hfd : PiNat.firstDiff (PiNat.shift^[n] η) (PiNat.shift^[n] ω) = 0 := by
    by_contra hpos
    exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- The one-sided shift cascade `fun _ : Unit ↦ PiNat.shift` on $\Sigma_2^+ = (\mathbb{N} \to
\mathrm{Bool})$ has dense periodic points (`PiNat.dense_shiftPeriodicSet`) and is a sensitive IFS
with sensitivity constant $1$. -/
theorem isSensitiveIFS_cantorShift :
    IsSensitiveIFS (fun _ : Unit ↦ (PiNat.shift : (ℕ → Bool) → (ℕ → Bool))) := by
  refine isSensitiveIFS_of_forall_open_exists ⟨1, zero_lt_one, fun U hU hne ↦ ?_⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := k + 1
  have hcyl_sub : PiNat.cylinder z n ⊆ U := fun y hy ↦ hball <|
    (PiNat.mem_cylinder_iff_dist_le.mp hy).trans_lt
      ((pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)).trans hk)
  let C₀ : Set (ℕ → Bool) := PiNat.cylinder (Function.update z n false) (n + 1)
  let C₁ : Set (ℕ → Bool) := PiNat.cylinder (Function.update z n true) (n + 1)
  have hC₀_open : IsOpen C₀ := PiNat.isOpen_cylinder _ _ _
  have hC₁_open : IsOpen C₁ := PiNat.isOpen_cylinder _ _ _
  have hC₀_ne : C₀.Nonempty := ⟨_, PiNat.self_mem_cylinder _ _⟩
  have hC₁_ne : C₁.Nonempty := ⟨_, PiNat.self_mem_cylinder _ _⟩
  obtain ⟨x₁, hx₁C₀, _⟩ := (PiNat.dense_shiftPeriodicSet (α := Bool)).inter_open_nonempty
    C₀ hC₀_open hC₀_ne
  obtain ⟨x₂, hx₂C₁, _⟩ := (PiNat.dense_shiftPeriodicSet (α := Bool)).inter_open_nonempty
    C₁ hC₁_open hC₁_ne
  have hx₁U : x₁ ∈ U := hcyl_sub fun i hi ↦ by
    have h := PiNat.mem_cylinder_iff.mp hx₁C₀ i (Nat.lt_succ_of_lt hi)
    rwa [Function.update_of_ne hi.ne] at h
  have hx₂U : x₂ ∈ U := hcyl_sub fun i hi ↦ by
    have h := PiNat.mem_cylinder_iff.mp hx₂C₁ i (Nat.lt_succ_of_lt hi)
    rwa [Function.update_of_ne hi.ne] at h
  have hx₁_n : x₁ n = false := by
    have h := PiNat.mem_cylinder_iff.mp hx₁C₀ n (Nat.lt_succ_self n)
    rwa [Function.update_self] at h
  have hx₂_n : x₂ n = true := by
    have h := PiNat.mem_cylinder_iff.mp hx₂C₁ n (Nat.lt_succ_self n)
    rwa [Function.update_self] at h
  have h0_ne : (PiNat.shift^[n] x₁) 0 ≠ (PiNat.shift^[n] x₂) 0 := by
    rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply, Nat.zero_add, hx₁_n, hx₂_n]
    exact Bool.false_ne_true
  have hne_shift : PiNat.shift^[n] x₁ ≠ PiNat.shift^[n] x₂ := fun h ↦ h0_ne (congr_fun h 0)
  have hfd : PiNat.firstDiff (PiNat.shift^[n] x₁) (PiNat.shift^[n] x₂) = 0 := by
    by_contra hpos
    exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  refine ⟨x₁, hx₁U, x₂, hx₂U, PiNat.shift^[n],
    iterate_mem_ifsSemigroup _ () (Nat.succ_pos k), ?_⟩
  rw [PiNat.dist_eq_of_ne hne_shift, hfd, pow_zero]

end CantorPrependExample

end Papers.arxiv_2303_12349

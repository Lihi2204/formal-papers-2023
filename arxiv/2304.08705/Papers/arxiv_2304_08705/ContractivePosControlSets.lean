module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08705.AffineGroupSystem
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contractive Positive Control Sets for Fiber-Preserving Affine Systems

This module formalizes Section 3 ($0 < d < 1$) of Cavalheiro, Santana, and Cossich
(`arXiv:2304.08705v1`) for the fiber-preserving discrete-time linear control system
$f_u(x, y) = (x, a(x - 1) + d y + g(u) x)$ on $\mathrm{Aff}(2, \mathbb{R})_+$ over a compact
connected control space $U$ with continuous $g : U \to \mathbb{R}$. All results are proved under
standard Lean axioms.

## Main declarations

- `contractivePosControlSet`, `contractivePosControlSet_def`, `mem_contractivePosControlSet_iff`:
  vertical interval sets $D_x = \{x\} \times [m(x)/(1 - d), M(x)/(1 - d)]$ for $0 < d < 1$.
- `contractivePosControlSet_nonempty`, `contractivePosControlSet_invariant`,
  `contractivePosControlSet_approxCtrl`: nonemptiness, forward controlled invariance, and
  approximate controllability on $D_x$.
- `isControlSet_contractivePosControlSet`: verification that each $D_x$ is a control set
  (Proposition 7, `\label{controlsetdpos}` / `\label{form1}`).
- `eq_contractivePosControlSet_of_isControlSet`: classification showing every control set for
  $0 < d < 1$ has the form $D_x$ for a unique $x \in \mathbb{R}_+$ (Remark 8).
- `figure1_example_controlSet`: explicit instantiation on $U = [-1, 1]$, $g(u) = u$, $a = 0$,
  $0 < d < 1$, where $D_x = \{x\} \times [-x/(1 - d), x/(1 - d)]$ (Figure 1, `img5.jpeg`).
- `figure1_caption_origin_not_mem_controlSet`: explicit witness ($U = [-1, 1]$, $g(u) = u$,
  $a = -2$, $d = 1/2$, $x = 1/2$) showing that $(x, 0)$ need not belong to $D_x$ (and hence need
  not lie in the relative interior of $D_x$), formalizing the remark in Figure 1's caption.
-/

public section

namespace Papers.arxiv_2304_08705

/-! ### Auxiliary drift sum identities and bounds -/

section DriftSumHelpers

/-- Geometric series identity $\sum_{j=0}^{k-1} d^{k-1-j} = \frac{1 - d^k}{1 - d}$ for $d \neq 1$.
-/
private lemma geomSum_eq (d : ℝ) (hd1 : d ≠ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, d ^ (k - 1 - j) = (1 - d ^ k) / (1 - d) := by
  have h := affFiberSum_const (0 : ℝ) d hd1 (fun _ : Unit ↦ (1 : ℝ)) 1 () k
  rw [affFiberSum_def] at h
  simp only [drift_def, zero_add, mul_one, sub_zero] at h
  exact h

/-- Upper bound on `affFiberSum` by `((1 - d ^ k) / (1 - d)) * maxDrift a g x` when $0 < d < 1$. -/
private lemma affFiberSum_le_of_pos {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) (k : ℕ) :
    affFiberSum a d g x u k ≤ ((1 - d ^ k) / (1 - d)) * maxDrift a g x := by
  rw [affFiberSum_def]
  calc
    ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * drift a g (u j) x
        ≤ ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * maxDrift a g x := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (drift_le_maxDrift hUcomp a hg x (u j))
            (pow_nonneg hd0.le _)
    _ = (∑ j ∈ Finset.range k, d ^ (k - 1 - j)) * maxDrift a g x := by
          rw [← Finset.sum_mul]
    _ = ((1 - d ^ k) / (1 - d)) * maxDrift a g x := by
          rw [geomSum_eq d (ne_of_lt hd1) k]

/-- Lower bound on `affFiberSum` by `((1 - d ^ k) / (1 - d)) * minDrift a g x` when $0 < d < 1$. -/
private lemma le_affFiberSum_of_pos {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) (k : ℕ) :
    ((1 - d ^ k) / (1 - d)) * minDrift a g x ≤ affFiberSum a d g x u k := by
  rw [affFiberSum_def]
  calc
    ((1 - d ^ k) / (1 - d)) * minDrift a g x
        = (∑ j ∈ Finset.range k, d ^ (k - 1 - j)) * minDrift a g x := by
          rw [geomSum_eq d (ne_of_lt hd1) k]
    _ = ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * minDrift a g x := by
          rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * drift a g (u j) x := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (minDrift_le_drift hUcomp a hg x (u j))
            (pow_nonneg hd0.le _)

end DriftSumHelpers

/-! ### Contractive positive case $0 < d < 1$ (Proposition 7 and Remark 8) -/

section ContractivePos

/-- Vertical interval control set
$D_x = \{x\} \times \left[\frac{m(x)}{1 - d}, \frac{M(x)}{1 - d}\right]$
for the fiber-preserving affine system in the contractive regime $0 < d < 1$. -/
def contractivePosControlSet {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal) : Set AffTwoPos :=
  {p | p.1 = x ∧ p.2 ∈ Set.Icc (minDrift a g x.1 / (1 - d)) (maxDrift a g x.1 / (1 - d))}

/-- Definitional unfolding of `contractivePosControlSet`. -/
theorem contractivePosControlSet_def {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal) :
    contractivePosControlSet a d g x =
      {p | p.1 = x ∧ p.2 ∈ Set.Icc (minDrift a g x.1 / (1 - d)) (maxDrift a g x.1 / (1 - d))} := by
  rfl

/-- Membership characterization for `contractivePosControlSet`. -/
@[simp, grind =]
lemma mem_contractivePosControlSet_iff {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal)
    (p : AffTwoPos) :
    p ∈ contractivePosControlSet a d g x ↔
      p.1 = x ∧ minDrift a g x.1 / (1 - d) ≤ p.2 ∧ p.2 ≤ maxDrift a g x.1 / (1 - d) := by
  rfl

private theorem dynamics_biTrajectory_affFiberStep_natCast {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ :=
  biTrajectory_affFiberStep_natCast a d hd g x y u k

/-- Nonemptiness of `contractivePosControlSet a d g x` for $d < 1$. -/
theorem contractivePosControlSet_nonempty {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd1 : d < 1) {g : U → ℝ}
    (hg : Continuous g) (x : PosReal) :
    (contractivePosControlSet a d g x).Nonempty := by
  refine ⟨⟨x, minDrift a g x.1 / (1 - d)⟩, rfl, le_rfl, ?_⟩
  exact div_le_div_of_nonneg_right (minDrift_le_maxDrift hUcomp a hg x.1) (by linarith)

/-- Forward invariance of `contractivePosControlSet a d g x` under all controls for $0 < d < 1$. -/
theorem contractivePosControlSet_invariant {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) (x : PosReal) {p : AffTwoPos}
    (hp : p ∈ contractivePosControlSet a d g x) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) p u k ∈
      contractivePosControlSet a d g x := by
  rcases p with ⟨x', y⟩
  rw [mem_contractivePosControlSet_iff] at hp
  obtain ⟨hx', hy_lo, hy_hi⟩ := hp
  subst hx'
  rw [dynamics_biTrajectory_affFiberStep_natCast, mem_contractivePosControlSet_iff]
  refine ⟨rfl, ?_, ?_⟩
  · have hsum := le_affFiberSum_of_pos hUcomp a d hd0 hd1 hg x'.1 u k
    have hpow : d ^ k * (minDrift a g x'.1 / (1 - d)) ≤ d ^ k * y :=
      mul_le_mul_of_nonneg_left hy_lo (pow_nonneg hd0.le k)
    have h1d : 1 - d ≠ 0 := by linarith
    have hid : ((1 - d ^ k) / (1 - d)) * minDrift a g x'.1 + d ^ k * (minDrift a g x'.1 / (1 - d)) =
        minDrift a g x'.1 / (1 - d) := by
      field_simp
      ring
    linarith
  · have hsum := affFiberSum_le_of_pos hUcomp a d hd0 hd1 hg x'.1 u k
    have hpow : d ^ k * y ≤ d ^ k * (maxDrift a g x'.1 / (1 - d)) :=
      mul_le_mul_of_nonneg_left hy_hi (pow_nonneg hd0.le k)
    have h1d : 1 - d ≠ 0 := by linarith
    have hid : ((1 - d ^ k) / (1 - d)) * maxDrift a g x'.1 + d ^ k * (maxDrift a g x'.1 / (1 - d)) =
        maxDrift a g x'.1 / (1 - d) := by
      field_simp
      ring
    linarith

/-- Approximate controllability within `contractivePosControlSet a d g x` for $0 < d < 1$ via
constant controls. -/
theorem contractivePosControlSet_approxCtrl {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g) (x : PosReal)
    {p q : AffTwoPos} (hp : p ∈ contractivePosControlSet a d g x)
    (hq : q ∈ contractivePosControlSet a d g x) :
    q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) p) := by
  rcases p with ⟨x₁, z⟩
  rcases q with ⟨x₂, y⟩
  rw [mem_contractivePosControlSet_iff] at hp hq
  dsimp only at hp hq
  obtain ⟨hx₁, _⟩ := hp
  obtain ⟨hx₂, hy_lo, hy_hi⟩ := hq
  subst hx₁ hx₂
  have h1d_pos : 0 < 1 - d := by linarith
  have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
  have hy_drift : (1 - d) * y ∈ Set.Icc (minDrift a g x₂.1) (maxDrift a g x₂.1) := by
    refine ⟨?_, ?_⟩
    · calc
        minDrift a g x₂.1 = (1 - d) * (minDrift a g x₂.1 / (1 - d)) := by field_simp
        _ ≤ (1 - d) * y := mul_le_mul_of_nonneg_left hy_lo h1d_pos.le
    · calc
        (1 - d) * y ≤ (1 - d) * (maxDrift a g x₂.1 / (1 - d)) :=
          mul_le_mul_of_nonneg_left hy_hi h1d_pos.le
        _ = maxDrift a g x₂.1 := by field_simp
  rw [← range_drift_eq_Icc hUcomp hUconn a hg x₂.1] at hy_drift
  obtain ⟨u_y, hu_y⟩ := hy_drift
  let u : ℤ → U := fun _ ↦ u_y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htend : Filter.Tendsto (fun k : ℕ ↦ d ^ k * |z - y|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd1).mul_const |z - y|
  have hev : ∀ᶠ k : ℕ in Filter.atTop, d ^ k * |z - y| < ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let k : ℕ := N + 1
  refine ⟨Dynamics.biTrajectory (affFiberStep a d (ne_of_gt hd0) g) ⟨x₂, z⟩ u k, ?_, ?_⟩
  · rw [Dynamics.mem_reachableSet_iff]
    exact ⟨k, by omega, u, rfl⟩
  · dsimp only at hu_y
    rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber,
      affFiberSum_const a d (ne_of_lt hd1) g x₂.1 u_y k, hu_y]
    have hcalc : y - (((1 - d ^ k) / (1 - d)) * ((1 - d) * y) + d ^ k * z) =
        -(d ^ k * (z - y)) := by
      field_simp
      ring
    rw [hcalc, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hd0.le k)]
    exact hN k (by omega)

/-- Any state `(x, z)` lying in the closure of its own positive-time reachable set under
`affFiberStep` with $0 < d < 1$ must satisfy $z \in [m(x)/(1-d), M(x)/(1-d)]$. -/
private lemma mem_contractivePosControlSet_of_mem_closure_self {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    {g : U → ℝ} (hg : Continuous g) {q : AffTwoPos}
    (hq : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) q)) :
    q ∈ contractivePosControlSet a d g q.1 := by
  rcases q with ⟨x, z⟩
  rw [mem_contractivePosControlSet_iff]
  refine ⟨rfl, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    set m₁ : ℝ := minDrift a g x.1 / (1 - d)
    have h1d_pos : 0 < 1 - d := by linarith
    have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
    have hε : 0 < (1 - d) * (m₁ - z) := mul_pos h1d_pos (sub_pos.mpr hlt)
    rw [Metric.mem_closure_iff] at hq
    obtain ⟨w, hw_reach, hw_dist⟩ := hq ((1 - d) * (m₁ - z)) hε
    rw [Dynamics.mem_reachableSet_iff] at hw_reach
    obtain ⟨k, hk1, u, rfl⟩ := hw_reach
    rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber] at hw_dist
    have hsum := le_affFiberSum_of_pos hUcomp a d hd0 hd1 hg x.1 u k
    have hdk_le : d ^ k ≤ d := by
      simpa using pow_le_pow_of_le_one hd0.le hd1.le hk1
    have hdk_mul : d * (z - m₁) ≤ d ^ k * (z - m₁) :=
      mul_le_mul_of_nonpos_right hdk_le (by linarith)
    have hid : ((1 - d ^ k) / (1 - d)) * minDrift a g x.1 + d ^ k * z =
        m₁ + d ^ k * (z - m₁) := by
      dsimp [m₁]
      field_simp
      ring
    have hlow : z + (1 - d) * (m₁ - z) ≤ affFiberSum a d g x.1 u k + d ^ k * z := by
      linarith
    have habs : (1 - d) * (m₁ - z) ≤ |z - (affFiberSum a d g x.1 u k + d ^ k * z)| := by
      have hneg : (1 - d) * (m₁ - z) ≤ -(z - (affFiberSum a d g x.1 u k + d ^ k * z)) := by
        linarith
      exact hneg.trans (neg_le_abs _)
    linarith
  · by_contra hgt
    push Not at hgt
    set M₁ : ℝ := maxDrift a g x.1 / (1 - d)
    have h1d_pos : 0 < 1 - d := by linarith
    have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
    have hε : 0 < (1 - d) * (z - M₁) := mul_pos h1d_pos (sub_pos.mpr hgt)
    rw [Metric.mem_closure_iff] at hq
    obtain ⟨w, hw_reach, hw_dist⟩ := hq ((1 - d) * (z - M₁)) hε
    rw [Dynamics.mem_reachableSet_iff] at hw_reach
    obtain ⟨k, hk1, u, rfl⟩ := hw_reach
    rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber] at hw_dist
    have hsum := affFiberSum_le_of_pos hUcomp a d hd0 hd1 hg x.1 u k
    have hdk_le : d ^ k ≤ d := by
      simpa using pow_le_pow_of_le_one hd0.le hd1.le hk1
    have hdk_mul : d ^ k * (z - M₁) ≤ d * (z - M₁) :=
      mul_le_mul_of_nonneg_right hdk_le (by linarith)
    have hid : ((1 - d ^ k) / (1 - d)) * maxDrift a g x.1 + d ^ k * z =
        M₁ + d ^ k * (z - M₁) := by
      dsimp [M₁]
      field_simp
      ring
    have hhigh : affFiberSum a d g x.1 u k + d ^ k * z ≤ z - (1 - d) * (z - M₁) := by
      linarith
    have habs : (1 - d) * (z - M₁) ≤ |z - (affFiberSum a d g x.1 u k + d ^ k * z)| := by
      have hpos : (1 - d) * (z - M₁) ≤ z - (affFiberSum a d g x.1 u k + d ^ k * z) := by
        linarith
      exact hpos.trans (le_abs_self _)
    linarith

/-- Proposition 7 (`\label{controlsetdpos}` / `\label{form1}`): every vertical interval
$D_x = \{x\} \times [m(x)/(1-d), M(x)/(1-d)]$ is a control set for `affFiberStep a d hd g` when
$0 < d < 1$. -/
theorem isControlSet_contractivePosControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g) (x : PosReal) :
    Dynamics.IsControlSet (affFiberStep a d (ne_of_gt hd0) g)
      (contractivePosControlSet a d g x) := by
  refine ⟨contractivePosControlSet_nonempty hUcomp a d hd1 hg x,
    fun p hp ↦ ⟨fun _ ↦ Classical.arbitrary U,
      fun k _ ↦ contractivePosControlSet_invariant hUcomp a d hd0 hd1 hg x hp _ k⟩,
    fun p hp q hq ↦ contractivePosControlSet_approxCtrl hUcomp hUconn a d hd0 hd1 hg x hp hq,
    fun D' hsub _ hctrl ↦ ?_⟩
  apply Set.Subset.antisymm _ hsub
  intro q hq
  obtain ⟨p₀, hp₀⟩ := contractivePosControlSet_nonempty hUcomp a d hd1 hg x
  have hq_cl0 : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) p₀) :=
    hctrl p₀ (hsub hp₀) hq
  have hfiber_closed : IsClosed {r : AffTwoPos | r.1 = x} :=
    isClosed_singleton.preimage continuous_affTwoPos_fst
  have hreach_sub : Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) p₀ ⊆
      {r : AffTwoPos | r.1 = x} := by
    rcases p₀ with ⟨x₀, y₀⟩
    rw [mem_contractivePosControlSet_iff] at hp₀
    obtain ⟨hx₀, _⟩ := hp₀
    subst hx₀
    exact reachableSet_affFiberStep_subset_fiber a d (ne_of_gt hd0) g x₀ y₀
  have hqx : q.1 = x := hfiber_closed.closure_subset_iff.mpr hreach_sub hq_cl0
  have hq_self : q ∈ contractivePosControlSet a d g q.1 :=
    mem_contractivePosControlSet_of_mem_closure_self hUcomp a d hd0 hd1 hg (hctrl q hq hq)
  rwa [hqx] at hq_self

/-- Remark 8: complete classification of control sets for $0 < d < 1$; every control set $D$ of
`affFiberStep a d (ne_of_gt hd0) g` equals `contractivePosControlSet a d g x` for a unique
$x \in \mathbb{R}_+$. -/
theorem eq_contractivePosControlSet_of_isControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) {g : U → ℝ} (hg : Continuous g)
    {D : Set AffTwoPos} (hD : Dynamics.IsControlSet (affFiberStep a d (ne_of_gt hd0) g) D) :
    ∃! x : PosReal, D = contractivePosControlSet a d g x := by
  obtain ⟨p₀, hp₀⟩ := hD.1
  let x : PosReal := p₀.1
  have hsub : D ⊆ contractivePosControlSet a d g x := by
    intro q hq
    have hq_cl0 : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) p₀) :=
      hD.2.2.1 p₀ hp₀ hq
    have hfiber_closed : IsClosed {r : AffTwoPos | r.1 = x} :=
      isClosed_singleton.preimage continuous_affTwoPos_fst
    have hreach_sub : Dynamics.reachableSet (affFiberStep a d (ne_of_gt hd0) g) p₀ ⊆
        {r : AffTwoPos | r.1 = x} := by
      rcases p₀ with ⟨x₀, y₀⟩
      exact reachableSet_affFiberStep_subset_fiber a d (ne_of_gt hd0) g x₀ y₀
    have hqx : q.1 = x := hfiber_closed.closure_subset_iff.mpr hreach_sub hq_cl0
    have hq_self : q ∈ contractivePosControlSet a d g q.1 :=
      mem_contractivePosControlSet_of_mem_closure_self hUcomp a d hd0 hd1 hg (hD.2.2.1 q hq hq)
    rwa [hqx] at hq_self
  have hDx := isControlSet_contractivePosControlSet hUcomp hUconn a d hd0 hd1 hg x
  have heq : D = contractivePosControlSet a d g x := hD.eq_of_subset hDx hsub
  refine ⟨x, heq, ?_⟩
  intro x' hx'
  obtain ⟨q, hq⟩ := contractivePosControlSet_nonempty hUcomp a d hd1 hg x'
  have hqx' : q.1 = x' := (mem_contractivePosControlSet_iff a d g x' q).mp hq |>.1
  rw [← hx', heq, mem_contractivePosControlSet_iff] at hq
  exact hqx'.symm.trans hq.1

end ContractivePos

/-! ### Concrete instantiations for Figure 1 (`img5.jpeg`) -/

section ConcreteExample

/-- Extremal drift formulas for $U = [-1, 1]$ and $g(u) = u$ at $x > 0$. -/
private lemma unitInterval_minDrift_maxDrift (a : ℝ) (x : PosReal) :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ)
    minDrift a g x.1 = (a - 1) * x.1 - a ∧ maxDrift a g x.1 = (a + 1) * x.1 - a := by
  intro U g
  have : Nonempty U := ⟨⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hg : Continuous g := continuous_subtype_val
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  let u_m : U := ⟨-1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  let u_M : U := ⟨1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hum : g u_m = sInf (Set.range g) := by
    apply le_antisymm
    · refine le_csInf (Set.range_nonempty g) ?_
      rintro _ ⟨u, rfl⟩
      exact u.2.1
    · exact csInf_le hcomp_g.bddBelow (Set.mem_range_self u_m)
  have huM : g u_M = sSup (Set.range g) := by
    apply le_antisymm
    · exact le_csSup hcomp_g.bddAbove (Set.mem_range_self u_M)
    · refine csSup_le (Set.range_nonempty g) ?_
      rintro _ ⟨u, rfl⟩
      exact u.2.2
  refine ⟨?_, ?_⟩
  · rw [minDrift_eq_of_pos hUcomp a hg x.2 hum]
    dsimp [g, u_m]
    ring
  · rw [maxDrift_eq_of_pos hUcomp a hg x.2 huM]

/-- **Figure 1 (`img5.jpeg`) instantiation**: for $U = [-1, 1]$, $g(u) = u$ (satisfying the
standing hypothesis $g(0) = 0$), $a = 0$, and $0 < d < 1$, for every $x \in \mathbb{R}_+$ the
control set `contractivePosControlSet 0 d g x` equals $\{x\} \times [-x/(1 - d), x/(1 - d)]$ and
is a control set. -/
theorem figure1_example_controlSet (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (x : PosReal) :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ)
    (∃ h0 : (0 : ℝ) ∈ U, g ⟨0, h0⟩ = 0) ∧
    contractivePosControlSet (0 : ℝ) d g x =
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-x.1 / (1 - d)) (x.1 / (1 - d))} ∧
    Dynamics.IsControlSet
      (affFiberStep (0 : ℝ) d (ne_of_gt hd0) g)
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-x.1 / (1 - d)) (x.1 / (1 - d))} := by
  intro U g
  have : Nonempty U := ⟨⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hUconn : IsConnected (Set.univ : Set U) :=
    @isConnected_univ U _
      (isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)))
  have hg : Continuous g := continuous_subtype_val
  obtain ⟨hmin, hmax⟩ := unitInterval_minDrift_maxDrift 0 x
  have hmin0 : minDrift 0 g x.1 = -x.1 := by
    rw [hmin]
    ring
  have hmax0 : maxDrift 0 g x.1 = x.1 := by
    rw [hmax]
    ring
  have heq : contractivePosControlSet 0 d g x =
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-x.1 / (1 - d)) (x.1 / (1 - d))} := by
    rw [contractivePosControlSet_def, hmin0, hmax0]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, rfl⟩, heq, ?_⟩
  rw [← heq]
  exact isControlSet_contractivePosControlSet hUcomp hUconn 0 d hd0 hd1 hg x

/-- **Figure 1 caption remark (`article.tex:291`)**: in the general case, $(x, 0)$ need not lie in
the relative interior (by the induced topology) of $D_x$. For $U = [-1, 1]$, $g(u) = u$ (with
$g(0) = 0$), $a = -2$, $d = 1/2$, and $x = 1/2$, we have $m(1/2) = 1/2 > 0$, so
$D_x = \{1/2\} \times [1, 3]$ is a control set lying strictly above $y = 0$, and $(x, 0) \notin
D_x$.
-/
theorem figure1_caption_origin_not_mem_controlSet :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ)
    let x : PosReal := ⟨1 / 2, by norm_num⟩
    (∃ h0 : (0 : ℝ) ∈ U, g ⟨0, h0⟩ = 0) ∧
    0 < minDrift (-2 : ℝ) g x.1 ∧
    Dynamics.IsControlSet (affFiberStep (-2 : ℝ) (1 / 2) (by norm_num) g)
      (contractivePosControlSet (-2 : ℝ) (1 / 2) g x) ∧
    (⟨x, (0 : ℝ)⟩ : AffTwoPos) ∉ contractivePosControlSet (-2 : ℝ) (1 / 2) g x := by
  intro U g x
  have : Nonempty U := ⟨⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hUconn : IsConnected (Set.univ : Set U) :=
    @isConnected_univ U _
      (isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)))
  have hg : Continuous g := continuous_subtype_val
  obtain ⟨hmin, _⟩ := unitInterval_minDrift_maxDrift (-2) x
  have hmin_val : minDrift (-2 : ℝ) g x.1 = 1 / 2 := by
    rw [hmin]
    dsimp [x]
    ring
  have hmin_pos : 0 < minDrift (-2 : ℝ) g x.1 := by
    rw [hmin_val]
    norm_num
  have hcs : Dynamics.IsControlSet (affFiberStep (-2 : ℝ) (1 / 2) (by norm_num) g)
      (contractivePosControlSet (-2 : ℝ) (1 / 2) g x) :=
    isControlSet_contractivePosControlSet hUcomp hUconn (-2) (1 / 2)
      (by norm_num) (by norm_num) hg x
  refine ⟨⟨⟨by norm_num, by norm_num⟩, rfl⟩, hmin_pos, hcs, fun hmem ↦ ?_⟩
  rw [mem_contractivePosControlSet_iff, hmin_val] at hmem
  norm_num at hmem

end ConcreteExample

end Papers.arxiv_2304_08705

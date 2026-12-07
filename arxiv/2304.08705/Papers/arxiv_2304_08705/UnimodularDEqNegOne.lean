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

public import Papers.arxiv_2304_08705.UnimodularDEqOne

/-!
# Control Sets and Chain Controllability in the Unimodular Case $d = -1$

This module formalizes Section 5 (case $d = -1$) of Cavalheiro, Santana, and Cossich
(`arXiv:2304.08705v4`) for the fiber-preserving discrete-time linear control system on
`AffTwoPos` over a compact connected control space $U$. All results are proved under standard
Lean axioms.

## Main declarations

- `affFiberSum_neg_one_even_bounds`, `affFiberSum_neg_one_odd_bounds`: alternating even- and
  odd-horizon drift bounds when $d = -1$.
- `isChainControllable_univ_of_d_eq_neg_one`, `isChainControlSet_univ_of_d_eq_neg_one`,
  `eq_univ_of_isChainControlSet_of_d_eq_neg_one` (Proposition 17): when $d = -1$, every pair of
  states in `AffTwoPos` is chain controllable, `Set.univ` is a chain control set, and it is the
  unique chain control set.
- `isControlSet_fiberSet_of_d_eq_neg_one` (Proposition 17): when $d = -1$ and $m(x) < M(x)$,
  the vertical fiber $\{x\} \times \mathbb{R}$ is a control set.
- `counterexample_prop17_constant_control`, `prop17_nonempty_witness`: non-degeneracy
  counterexample at $m(x) = M(x)$ and concrete non-vacuity witness for Proposition 17.
-/

open scoped ContDiff

public section

namespace Papers.arxiv_2304_08705

private lemma affFiberSum_add_two_neg_one {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ)
    (u : ℤ → U) (k : ℕ) :
    affFiberSum a (-1) g x u (k + 2) =
      affFiberSum a (-1) g x u k + (drift a g (u (k + 1 : ℕ)) x - drift a g (u k) x) := by
  rw [affFiberSum_succ, affFiberSum_succ]
  ring

private lemma affFiberSum_neg_one_alt {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ)
    (v w : U) (r : ℕ) :
    affFiberSum a (-1) g x (fun j ↦ if Even j then v else w) (2 * r) =
      (r : ℝ) * (drift a g w x - drift a g v x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hstep, affFiberSum_add_two_neg_one, ih, Nat.cast_succ]
    have hev : Even (2 * (r : ℤ)) := ⟨(r : ℤ), by ring⟩
    have hodd : ¬ Even (2 * (r : ℤ) + 1) := by
      rintro ⟨m, hm⟩
      omega
    have hv : (if Even (2 * (r : ℤ)) then v else w) = v := ite_eq_left_iff.mpr (by tauto)
    have hw : (if Even (2 * (r : ℤ) + 1) then v else w) = w := ite_eq_right_iff.mpr (by tauto)
    push_cast
    rw [hv, hw]
    ring

/-- Even-horizon bounds for the alternating drift sum when $d = -1$: for $k = 2 r$,
$r (m(x) - M(x)) \le \sum_{j=0}^{2r-1} (-1)^{2r-1-j} p(u_j, x) \le r (M(x) - m(x))$. -/
theorem affFiberSum_neg_one_even_bounds {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    (x : ℝ) (u : ℤ → U) (r : ℕ) :
    (r : ℝ) * (minDrift a g x - maxDrift a g x) ≤ affFiberSum a (-1) g x u (2 * r) ∧
      affFiberSum a (-1) g x u (2 * r) ≤ (r : ℝ) * (maxDrift a g x - minDrift a g x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hstep, affFiberSum_add_two_neg_one]
    have hlo1 := minDrift_le_drift hUcomp a hg x (u (2 * (r : ℤ) + 1))
    have hhi1 := drift_le_maxDrift hUcomp a hg x (u (2 * (r : ℤ) + 1))
    have hlo0 := minDrift_le_drift hUcomp a hg x (u (2 * (r : ℤ)))
    have hhi0 := drift_le_maxDrift hUcomp a hg x (u (2 * (r : ℤ)))
    push_cast
    have hlin_lo : ((r : ℝ) + 1) * (minDrift a g x - maxDrift a g x) =
        (r : ℝ) * (minDrift a g x - maxDrift a g x) + (minDrift a g x - maxDrift a g x) := by
      ring
    have hlin_hi : ((r : ℝ) + 1) * (maxDrift a g x - minDrift a g x) =
        (r : ℝ) * (maxDrift a g x - minDrift a g x) + (maxDrift a g x - minDrift a g x) := by
      ring
    constructor
    · rw [hlin_lo]; linarith [ih.1]
    · rw [hlin_hi]; linarith [ih.2]

/-- Odd-horizon bounds for the alternating drift sum when $d = -1$: for $k = 2 r + 1$,
$r (m(x) - M(x)) + m(x) \le \sum_{j=0}^{2r} (-1)^{2r-j} p(u_j, x) \le r (M(x) - m(x)) + M(x)$. -/
theorem affFiberSum_neg_one_odd_bounds {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ} (hg : Continuous g)
    (x : ℝ) (u : ℤ → U) (r : ℕ) :
    (r : ℝ) * (minDrift a g x - maxDrift a g x) + minDrift a g x ≤
        affFiberSum a (-1) g x u (2 * r + 1) ∧
      affFiberSum a (-1) g x u (2 * r + 1) ≤
        (r : ℝ) * (maxDrift a g x - minDrift a g x) + maxDrift a g x := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add]
    rw [affFiberSum_succ, affFiberSum_zero, Nat.cast_zero]
    ring_nf
    exact ⟨minDrift_le_drift hUcomp a hg x (u 0), drift_le_maxDrift hUcomp a hg x (u 0)⟩
  | succ r ih =>
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
    rw [hstep, affFiberSum_add_two_neg_one]
    have hlo1 := minDrift_le_drift hUcomp a hg x (u (2 * (r : ℤ) + 1 + 1))
    have hhi1 := drift_le_maxDrift hUcomp a hg x (u (2 * (r : ℤ) + 1 + 1))
    have hlo0 := minDrift_le_drift hUcomp a hg x (u (2 * (r : ℤ) + 1))
    have hhi0 := drift_le_maxDrift hUcomp a hg x (u (2 * (r : ℤ) + 1))
    push_cast
    have hlin_lo : ((r : ℝ) + 1) * (minDrift a g x - maxDrift a g x) + minDrift a g x =
        ((r : ℝ) * (minDrift a g x - maxDrift a g x) + minDrift a g x) +
          (minDrift a g x - maxDrift a g x) := by
      ring
    have hlin_hi : ((r : ℝ) + 1) * (maxDrift a g x - minDrift a g x) + maxDrift a g x =
        ((r : ℝ) * (maxDrift a g x - minDrift a g x) + maxDrift a g x) +
          (maxDrift a g x - minDrift a g x) := by
      ring
    constructor
    · rw [hlin_lo]; linarith [ih.1]
    · rw [hlin_hi]; linarith [ih.2]

private lemma dynamics_biTrajectory_affFiberStep_natCast {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ :=
  biTrajectory_affFiberStep_natCast a d hd g x y u k

/-- For $d = -1$, every state $s \in \mathrm{Aff}(2,\mathbb{R})_+$ is $2$-periodic under every
constant control, so the entire state space $\mathrm{Aff}(2,\mathbb{R})_+$ is chain controllable. -/
theorem isChainControllable_univ_of_d_eq_neg_one {U : Type*} [Nonempty U] (a : ℝ) (g : U → ℝ)
    (p q : AffTwoPos) :
    Dynamics.IsChainControllable (affFiberStep a (-1) (by norm_num) g) p q := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let f := affFiberStep a (-1) (by norm_num) g
  refine isChainControllable_of_seg_fixed f p q 2 (by norm_num) fun t _ k _ ↦ ?_
  refine ⟨fun _ ↦ u₀, ?_⟩
  let s := segPt p q t
  change Dynamics.biTrajectory (affFiberStep a (-1) (by norm_num) g) ⟨s.1, s.2⟩ (fun _ ↦ u₀)
    ((2 * k : ℕ) : ℤ) = s
  rw [dynamics_biTrajectory_affFiberStep_natCast, affFiberSum_const a (-1) (by norm_num) g]
  have heven_pow : ((-1 : ℝ) ^ (2 * k)) = 1 := by
    rw [pow_mul]
    norm_num
  rw [heven_pow]
  simp [s]

/-- For $d = -1$, the whole state space $\mathrm{Aff}(2,\mathbb{R})_+$ is a chain control set
of the fiber-preserving affine system. -/
theorem isChainControlSet_univ_of_d_eq_neg_one {U : Type*} [Nonempty U] (a : ℝ) (g : U → ℝ) :
    Dynamics.IsChainControlSet (affFiberStep a (-1) (by norm_num) g) Set.univ := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  refine ⟨⟨⟨⟨1, zero_lt_one⟩, 0⟩, trivial⟩, fun _ _ ↦ ⟨fun _ ↦ u₀, fun _ ↦ trivial⟩, ?_, ?_⟩
  · intro p _ q _
    exact isChainControllable_univ_of_d_eq_neg_one a g p q
  · intro E' hsub _ _
    exact Set.Subset.antisymm (Set.subset_univ E') hsub

/-- For $d = -1$, `Set.univ` is the unique chain control set of the fiber-preserving affine
system. -/
theorem eq_univ_of_isChainControlSet_of_d_eq_neg_one {U : Type*} [Nonempty U] (a : ℝ) (g : U → ℝ)
    {E : Set AffTwoPos}
    (hE : Dynamics.IsChainControlSet (affFiberStep a (-1) (by norm_num) g) E) :
    E = Set.univ :=
  hE.eq_of_subset (isChainControlSet_univ_of_d_eq_neg_one a g) (Set.subset_univ E)

/-- For $d = -1$ and any $x \in \mathbb{R}_+$ with $m(x) < M(x)$, the vertical fiber
$\{x\} \times \mathbb{R}$ is a control set of the fiber-preserving affine system. -/
theorem isControlSet_fiberSet_of_d_eq_neg_one {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a : ℝ) {g : U → ℝ} (hg : Continuous g) (x : PosReal)
    (hdiff : minDrift a g x.1 < maxDrift a g x.1) :
    Dynamics.IsControlSet (affFiberStep a (-1) (by norm_num) g) (fiberSet x) := by
  have hd1 : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨fiberSet_nonempty x, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u₀⟩ := ‹Nonempty U›
    refine ⟨fun _ ↦ u₀, fun k _ ↦ ?_⟩
    have hpx : p = ⟨x, p.2⟩ := affTwoPos_ext (congrArg Subtype.val hp) rfl
    rw [mem_fiberSet_iff, hpx, dynamics_biTrajectory_affFiberStep_natCast]
  · intro p hp q hq
    apply subset_closure
    rw [Dynamics.mem_reachableSet_iff]
    let m : ℝ := minDrift a g x.1
    let M : ℝ := maxDrift a g x.1
    have hMm : 0 < M - m := sub_pos.mpr hdiff
    let Δ : ℝ := q.2 - p.2
    obtain ⟨R0, hR0⟩ := exists_nat_gt (|Δ| / (M - m))
    let r : ℕ := max 1 R0
    have hr1 : 1 ≤ r := le_max_left 1 R0
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
    have hr_gt : |Δ| / (M - m) < (r : ℝ) :=
      lt_of_lt_of_le hR0 (Nat.cast_le.mpr (le_max_right 1 R0))
    have habs_lt : |Δ| < (r : ℝ) * (M - m) := (div_lt_iff₀ hMm).mp hr_gt
    have hlow : m - M ≤ Δ / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]
      have habs : -|Δ| ≤ Δ := neg_abs_le Δ
      linarith
    have hhigh : Δ / (r : ℝ) ≤ M - m := by
      rw [div_le_iff₀ hrpos]
      have habs : Δ ≤ |Δ| := le_abs_self Δ
      linarith
    let φ : U × U → ℝ := fun uv ↦ drift a g uv.2 x.1 - drift a g uv.1 x.1
    have hφ_cont : Continuous φ :=
      ((continuous_drift a hg x.1).comp continuous_snd).sub
        ((continuous_drift a hg x.1).comp continuous_fst)
    have hconn_prod : IsConnected (Set.univ : Set (U × U)) := by
      rw [← Set.univ_prod_univ]
      exact hUconn.prod hUconn
    have hconn_range : IsConnected (Set.range φ) := by
      rw [← Set.image_univ]
      exact hconn_prod.image φ hφ_cont.continuousOn
    obtain ⟨u_m, hum⟩ := exists_minDrift hUcomp a hg x.1
    obtain ⟨u_M, huM⟩ := exists_maxDrift hUcomp a hg x.1
    have hmem_lo : m - M ∈ Set.range φ := ⟨(u_M, u_m), by simp [φ, hum, huM, m, M]⟩
    have hmem_hi : M - m ∈ Set.range φ := ⟨(u_m, u_M), by simp [φ, hum, huM, m, M]⟩
    have hmem_target : Δ / (r : ℝ) ∈ Set.range φ :=
      hconn_range.isPreconnected.ordConnected.out hmem_lo hmem_hi ⟨hlow, hhigh⟩
    obtain ⟨⟨v, w⟩, hvw⟩ := hmem_target
    dsimp only [φ] at hvw
    refine ⟨2 * r, by omega, fun j ↦ if Even j then v else w, ?_⟩
    have hpx : p = ⟨x, p.2⟩ := affTwoPos_ext (congrArg Subtype.val hp) rfl
    rw [hpx, dynamics_biTrajectory_affFiberStep_natCast, affFiberSum_neg_one_alt]
    have heven_pow : ((-1 : ℝ) ^ (2 * r)) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven_pow, hvw, mul_div_cancel₀ Δ hrpos.ne']
    exact affTwoPos_ext (congrArg Subtype.val hq.symm) (by dsimp [Δ]; ring)
  · intro D' hsub _ hctrl
    exact fiberSet_maximality a (-1) hd1 g x D' hsub hctrl

/-- Counterexample when $d = -1$ and $m(x) = M(x)$: for $U = [-1, 1]$, $g \equiv 0$, $a = 0$,
and $x = 1$, all standing hypotheses hold, $m(1) = M(1) = 0$, and the fiber $\{1\} \times
\mathbb{R}$
is not a control set, confirming the necessity of $m(x) < M(x)$ in Proposition 17. -/
theorem counterexample_prop17_constant_control :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun _ ↦ 0
    let x : PosReal := ⟨1, zero_lt_one⟩
    IsCompact U ∧
    Convex ℝ U ∧
    (0 : ℝ) ∈ interior U ∧
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)) ∧
    g (⟨0, ⟨by norm_num, by norm_num⟩⟩ : U) = 0 ∧
    minDrift (0 : ℝ) g 1 = 0 ∧
    maxDrift (0 : ℝ) g 1 = 0 ∧
    ¬ Dynamics.IsControlSet (affFiberStep 0 (-1) (by norm_num) g) (fiberSet x) := by
  intro U g x
  let u₀ : U := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hdrift_eq : ∀ u : U, drift (0 : ℝ) g u 1 = 0 := by
    intro u
    rw [drift_def]
    simp [g]
  have hmin : minDrift (0 : ℝ) g 1 = 0 := by
    rw [minDrift_def]
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; simp [hdrift_eq]⟩ ⟨u₀, by simp [hdrift_eq]⟩
    · refine le_csInf ⟨0, ⟨u₀, by simp [hdrift_eq]⟩⟩ ?_
      rintro _ ⟨u, rfl⟩
      simp [hdrift_eq]
  have hmax : maxDrift (0 : ℝ) g 1 = 0 := by
    rw [maxDrift_def]
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨u₀, by simp [hdrift_eq]⟩⟩ ?_
      rintro _ ⟨u, rfl⟩
      simp [hdrift_eq]
    · exact le_csSup ⟨0, by rintro _ ⟨u, rfl⟩; simp [hdrift_eq]⟩ ⟨u₀, by simp [hdrift_eq]⟩
  refine ⟨isCompact_Icc, convex_Icc (-1 : ℝ) 1, ?_, contDiff_const, rfl, hmin, hmax, fun hcs ↦ ?_⟩
  · rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · let p₀ : AffTwoPos := ⟨x, (0 : ℝ)⟩
    let q₀ : AffTwoPos := ⟨x, (2 : ℝ)⟩
    have hcl : q₀ ∈
        closure (Dynamics.reachableSet (affFiberStep 0 (-1) (by norm_num) g) p₀) :=
      hcs.2.2.1 p₀ rfl (show q₀ ∈ fiberSet x from rfl)
    obtain ⟨r, hr_reach, hr_dist⟩ := Metric.mem_closure_iff.mp hcl 1 zero_lt_one
    rw [Dynamics.mem_reachableSet_iff] at hr_reach
    obtain ⟨k, _, u, rfl⟩ := hr_reach
    have hp₀_eq : p₀ = ⟨x, p₀.2⟩ := rfl
    rw [hp₀_eq, dynamics_biTrajectory_affFiberStep_natCast] at hr_dist
    have hsum : affFiberSum (0 : ℝ) (-1) g x.1 u k = 0 := by
      rw [affFiberSum_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change (-1 : ℝ) ^ (k - 1 - j) * drift 0 g (u j) 1 = 0
      rw [hdrift_eq, mul_zero]
    have hr_eq : (⟨x, affFiberSum (0 : ℝ) (-1) g x.1 u k + (-1 : ℝ) ^ k * p₀.2⟩ : AffTwoPos) =
        p₀ := by
      rw [hsum]
      dsimp [p₀]
      simp
    rw [hr_eq, dist_fiber] at hr_dist
    norm_num at hr_dist

/-- Non-vacuity witness for Proposition 17: for $U = [-1, 1]$, $g(u) = u$, $a = 0$, $d = -1$,
and $x = 1$, all standing hypotheses hold, $m(1) < M(1)$, the vertical fiber
$\{1\} \times \mathbb{R}$ is a control set, `Set.univ` is a chain control set, and the entire
state space `AffTwoPos` is chain controllable. -/
theorem prop17_nonempty_witness :
    let U := Set.Icc (-1 : ℝ) 1
    let g : U → ℝ := fun u ↦ (u : ℝ)
    let x : PosReal := ⟨1, zero_lt_one⟩
    IsCompact U ∧
    Convex ℝ U ∧
    (0 : ℝ) ∈ interior U ∧
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t) ∧
    g (⟨0, ⟨by norm_num, by norm_num⟩⟩ : U) = 0 ∧
    minDrift (0 : ℝ) g 1 < maxDrift (0 : ℝ) g 1 ∧
    Dynamics.IsControlSet (affFiberStep 0 (-1) (by norm_num) g) (fiberSet x) ∧
    Dynamics.IsChainControlSet (affFiberStep 0 (-1) (by norm_num) g) Set.univ ∧
    ∀ p q : AffTwoPos,
      Dynamics.IsChainControllable (affFiberStep 0 (-1) (by norm_num) g) p q := by
  intro U g x
  let u_m : U := ⟨-1, ⟨by norm_num, by norm_num⟩⟩
  let u_M : U := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have : Nonempty U := ⟨u_m⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have : ConnectedSpace U := Subtype.connectedSpace (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hUconn : IsConnected (Set.univ : Set U) := isConnected_univ
  have hg : Continuous g := continuous_subtype_val
  have hdiff : minDrift (0 : ℝ) g x.1 < maxDrift (0 : ℝ) g x.1 := by
    have hm : minDrift (0 : ℝ) g 1 ≤ -1 := by
      calc
        minDrift (0 : ℝ) g 1 ≤ drift (0 : ℝ) g u_m 1 := minDrift_le_drift hUcomp 0 hg 1 u_m
        _ = -1 := by rw [drift_def]; dsimp [g, u_m]; norm_num
    have hM : 1 ≤ maxDrift (0 : ℝ) g 1 := by
      calc
        (1 : ℝ) = drift (0 : ℝ) g u_M 1 := by rw [drift_def]; dsimp [g, u_M]; norm_num
        _ ≤ maxDrift (0 : ℝ) g 1 := drift_le_maxDrift hUcomp 0 hg 1 u_M
    change minDrift (0 : ℝ) g 1 < maxDrift (0 : ℝ) g 1
    linarith
  refine ⟨isCompact_Icc, convex_Icc (-1 : ℝ) 1, ?_, contDiff_id, rfl, hdiff, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · exact isControlSet_fiberSet_of_d_eq_neg_one hUcomp hUconn 0 hg x hdiff
  · exact isChainControlSet_univ_of_d_eq_neg_one 0 g
  · exact isChainControllable_univ_of_d_eq_neg_one 0 g

end Papers.arxiv_2304_08705

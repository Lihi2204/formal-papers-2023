module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02148.Algorithms

import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Main Optimality and Algorithmic Convergence Theorems for Abstract Dynamic Programs

This module formalizes the five main optimality and algorithmic convergence theorems for regular
well-posed abstract dynamic programs on partially ordered sets from John Stachurski and Thomas J.
Sargent, *Dynamic Programs on Partially Ordered Sets* (`arXiv:2308.02148`,
`adps_3.tex`, Section 5 and Section 6.2), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_02148.fundamentalOptimalityHolds_of_downwardStable`: fundamental ADP
  optimality under downward stability and existence of a Bellman fixed point.
- `Papers.arxiv_2308_02148.fundamentalOptimalityHolds_of_isChainComplete`: fundamental ADP
  optimality on chain-complete posets with $\bot$.
- `Papers.arxiv_2308_02148.fundamentalOptimality_and_convergence_of_isOmegaContinuous`:
  fundamental ADP optimality and convergence of VFI, HPI, and OPI under $\omega$-chain completeness
  (with $\bot$) and $\omega$-order continuity.
- `Papers.arxiv_2308_02148.fundamentalOptimalityHolds_and_hpiConvergesFinitely_of_isFiniteADP`,
  `Papers.arxiv_2308_02148.empty_adp_not_fundamentalOptimalityHolds`: fundamental ADP optimality
  and finite-step HPI convergence for finite order-stable ADPs on nonempty posets, paired with the
  empty-poset sharpness check.
- `Papers.arxiv_2308_02148.fundamentalOptimality_and_convergence_of_isCountablyDedekindComplete`:
  fundamental ADP optimality and convergence of VFI, HPI, and OPI on countably Dedekind complete
  posets under $\omega$-order continuity, order stability, and boundedness from above.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Section 5 & Section 6.2 (`Remaining Proofs`,
  lines 1252–1330):
  - Theorem 5.1: `isGreatest_lifetimeValues_of_satisfiesBellman`,
    `fundamentalOptimalityHolds_of_downwardStable`,
    `fundamentalOptimalityHolds_of_downwardStable_of_bellmanOp_eq`.
  - Theorem 5.2: `isADPOrderStable_of_isChainComplete`,
    `fundamentalOptimalityHolds_of_isChainComplete`.
  - Theorem 5.3: `isADPOrderStable_of_isOmegaContinuous`,
    `fundamentalOptimalityHolds_of_isOmegaContinuous`, `vfiConverges_of_isOmegaContinuous`,
    `vfi_opi_hpi_converge_of_isOmegaContinuous`,
    `fundamentalOptimality_and_convergence_of_isOmegaContinuous`.
  - Theorem 5.4: `fundamentalOptimalityHolds_of_isFiniteADP`,
    `hpiConvergesFinitely_of_isFiniteADP`, `hpiConverges_of_isFiniteADP`,
    `fundamentalOptimalityHolds_and_hpiConvergesFinitely_of_isFiniteADP`, and `[Nonempty V]`
    sharpness check `empty_adp_not_fundamentalOptimalityHolds`.
  - Theorem 5.5:
    `fundamentalOptimalityHolds_of_isCountablyDedekindComplete`,
    `vfiConverges_of_isCountablyDedekindComplete`,
    `vfi_opi_hpi_converge_of_isCountablyDedekindComplete`,
    `fundamentalOptimality_and_convergence_of_isCountablyDedekindComplete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02148

/-! ### 1. Downward Stability and Bellman Fixed Points -/

section DownwardStableOptimality
variable {σ V : Type*} [PartialOrder V]

/-- In a regular downward-stable abstract dynamic program, every solution to the Bellman equation
is the greatest element of `lifetimeValues T`. -/
theorem isGreatest_lifetimeValues_of_satisfiesBellman {T : σ → V →o V}
    (hReg : IsRegular T) (hDown : IsADPDownwardStable T) {v : V} (hv : SatisfiesBellman T v) :
    IsGreatest (lifetimeValues T) v := by
  obtain ⟨s, hs⟩ := isRegular_iff.mp hReg v
  have hsv : T s v = v := hs.isLUB.unique (satisfiesBellman_iff.mp hv)
  refine ⟨mem_lifetimeValues_iff.mpr ⟨s, hsv⟩, fun w hw ↦ ?_⟩
  obtain ⟨t, htw⟩ := mem_lifetimeValues_iff.mp hw
  rw [eq_policyValue_of_fixed hDown.isWellPosed htw]
  exact hDown.policyValue_le hDown.isWellPosed ((satisfiesBellman_iff.mp hv).1 ⟨t, rfl⟩)

/-- If a regular abstract dynamic program `T` is downward stable and admits at least one solution
to the Bellman equation in `V`, then the fundamental ADP optimality properties hold. -/
theorem fundamentalOptimalityHolds_of_downwardStable {T : σ → V →o V}
    (hReg : IsRegular T) (hDown : IsADPDownwardStable T)
    (hFix : ∃ v : V, SatisfiesBellman T v) :
    FundamentalOptimalityHolds T hDown.isWellPosed := by
  obtain ⟨vStar, hvStar_bell⟩ := hFix
  have hvStar_great : IsGreatest (lifetimeValues T) vStar :=
    isGreatest_lifetimeValues_of_satisfiesBellman hReg hDown hvStar_bell
  refine fundamentalOptimalityHolds_of_isGreatest_of_satisfiesBellman_iff
    hDown.isWellPosed hvStar_great fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · exact (isGreatest_lifetimeValues_of_satisfiesBellman hReg hDown hv).unique hvStar_great
  · rintro rfl; exact hvStar_bell

/-- Operator form of downward-stable optimality: if a regular downward-stable ADP admits a fixed
point of `bellmanOp T hReg.hasBellmanSup`, then `FundamentalOptimalityHolds` holds. -/
theorem fundamentalOptimalityHolds_of_downwardStable_of_bellmanOp_eq {T : σ → V →o V}
    (hReg : IsRegular T) (hDown : IsADPDownwardStable T)
    (hFix : ∃ v : V, bellmanOp T hReg.hasBellmanSup v = v) :
    FundamentalOptimalityHolds T hDown.isWellPosed := by
  obtain ⟨v, hv⟩ := hFix
  exact fundamentalOptimalityHolds_of_downwardStable hReg hDown
    ⟨v, (satisfiesBellman_iff_bellmanOp_eq hReg.hasBellmanSup).mpr hv⟩

end DownwardStableOptimality

/-! ### 2. Chain Completeness -/

section ChainCompleteOptimality
variable {σ V : Type*} [PartialOrder V] [OrderBot V] [Order.IsChainComplete V]

/-- On a chain-complete poset with `⊥`, every well-posed abstract dynamic program is order stable
(requiring only `OrderBot V` rather than a top element). -/
theorem isADPOrderStable_of_isChainComplete {T : σ → V →o V} (hWP : IsWellPosed T) :
    IsADPOrderStable T := by
  refine isADPOrderStable_iff.mpr fun s ↦ ?_
  refine Order.isOrderStable_of_subsingleton_fixedPoints_of_isChainComplete (T s).monotone ?_
  intro x hx y hy
  exact (eq_policyValue_of_fixed hWP hx).trans (eq_policyValue_of_fixed hWP hy).symm

/-- On a chain-complete poset with `⊥`, every regular well-posed abstract dynamic program satisfies
the fundamental ADP optimality properties (generalizing bounded chain-complete value spaces by
dropping any top-element assumption). -/
theorem fundamentalOptimalityHolds_of_isChainComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hWP : IsWellPosed T) :
    FundamentalOptimalityHolds T hWP := by
  have hOS : IsADPOrderStable T := isADPOrderStable_of_isChainComplete hWP
  obtain ⟨v, hv⟩ := Order.nonempty_fixedPoints_of_isChainComplete
    (bellmanOp T hReg.hasBellmanSup).monotone
  exact fundamentalOptimalityHolds_of_downwardStable_of_bellmanOp_eq hReg hOS.isDownwardStable
    ⟨v, hv⟩

end ChainCompleteOptimality

/-! ### 3. Countable Chain Completeness and $\omega$-Order Continuity -/

section OmegaContinuousOptimality
variable {σ V : Type*} [PartialOrder V] [OrderBot V] [Order.IsOmegaChainComplete V]

/-- On an $\omega$-chain-complete poset with `⊥`, every well-posed $\omega$-order continuous
abstract dynamic program is order stable. -/
theorem isADPOrderStable_of_isOmegaContinuous {T : σ → V →o V} (hWP : IsWellPosed T)
    (hOC : IsADPOmegaContinuous T) : IsADPOrderStable T := by
  refine isADPOrderStable_iff.mpr fun s ↦ ?_
  refine Order.isOrderStable_of_subsingleton_fixedPoints_of_isOmegaContinuous
    (isADPOmegaContinuous_iff.mp hOC s) fun x hx y hy ↦ ?_
  exact (eq_policyValue_of_fixed hWP hx).trans (eq_policyValue_of_fixed hWP hy).symm

/-- On an $\omega$-chain-complete poset with `⊥`, every regular well-posed $\omega$-order continuous
abstract dynamic program satisfies the fundamental ADP optimality properties. -/
theorem fundamentalOptimalityHolds_of_isOmegaContinuous {T : σ → V →o V}
    (hReg : IsRegular T) (hWP : IsWellPosed T) (hOC : IsADPOmegaContinuous T) :
    FundamentalOptimalityHolds T hWP := by
  have hOS : IsADPOrderStable T := isADPOrderStable_of_isOmegaContinuous hWP hOC
  have hBellOC := isOmegaContinuous_bellmanOp_of_isRegular hOC hReg
  obtain ⟨v, hv⟩ := Order.nonempty_fixedPoints_of_isOmegaContinuous hBellOC
  exact fundamentalOptimalityHolds_of_downwardStable_of_bellmanOp_eq hReg hOS.isDownwardStable
    ⟨v, hv⟩

/-- On an $\omega$-chain-complete poset with `⊥`, VFI converges to the optimal value function for
every regular well-posed $\omega$-order continuous abstract dynamic program. -/
theorem vfiConverges_of_isOmegaContinuous {T : σ → V →o V}
    (hReg : IsRegular T) (hWP : IsWellPosed T) (hOC : IsADPOmegaContinuous T) :
    VFIConverges T hReg.hasBellmanSup
      (valueFunction T (fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC)) := by
  let hFO := fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC
  have hBellOC := isOmegaContinuous_bellmanOp_of_isRegular hOC hReg
  refine vfiConverges_iff.mpr fun v hv ↦ ?_
  have hv_le := (mem_bellmanSubsol_iff_le_bellmanOp hReg.hasBellmanSup).mp hv
  obtain ⟨x, hx_mt, hx_fix, _⟩ := Order.exists_fixedPoint_of_le_of_isOmegaContinuous hBellOC hv_le
  obtain rfl : x = valueFunction T hFO :=
    (bellmanOp_eq_iff_eq_valueFunction hFO hReg.hasBellmanSup).mp hx_fix
  exact hx_mt

/-- On an $\omega$-chain-complete poset with `⊥`, VFI, HPI, and `m`-step OPI (`1 ≤ m`) all converge
to the optimal value function for every regular well-posed $\omega$-order continuous ADP. -/
theorem vfi_opi_hpi_converge_of_isOmegaContinuous {T : σ → V →o V}
    (hReg : IsRegular T) (hWP : IsWellPosed T) (hOC : IsADPOmegaContinuous T) :
    VFIConverges T hReg.hasBellmanSup
        (valueFunction T (fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC)) ∧
      ∀ (g : V → σ), IsGreedySelector T g →
        HPIConverges T hWP g
          (valueFunction T (fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC)) ∧
        ∀ m ≥ 1, OPIConverges T g m
          (valueFunction T (fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC)) := by
  let hFO := fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC
  have hOS : IsADPOrderStable T := isADPOrderStable_of_isOmegaContinuous hWP hOC
  have hVFI : VFIConverges T hReg.hasBellmanSup (valueFunction T hFO) :=
    vfiConverges_of_isOmegaContinuous hReg hWP hOC
  have hvStar := isGreatest_valueFunction hFO
  refine ⟨hVFI, fun g hg ↦ ⟨?_, fun m hm ↦ ?_⟩⟩
  · exact hpiConverges_of_vfiConverges hOS.isUpwardStable hg hvStar hVFI
  · exact opiConverges_of_vfiConverges hOS.isUpwardStable hg hm hvStar hVFI

/-- Combined optimality and algorithmic convergence under $\omega$-chain completeness (with `⊥`)
and $\omega$-order continuity: the fundamental ADP optimality properties hold, and VFI, HPI, and
`m`-step OPI (`1 ≤ m`) all converge to the optimal value function. -/
theorem fundamentalOptimality_and_convergence_of_isOmegaContinuous {T : σ → V →o V}
    (hReg : IsRegular T) (hWP : IsWellPosed T) (hOC : IsADPOmegaContinuous T) :
    ∃ hFO : FundamentalOptimalityHolds T hWP,
      VFIConverges T hReg.hasBellmanSup (valueFunction T hFO) ∧
      ∀ (g : V → σ), IsGreedySelector T g →
        HPIConverges T hWP g (valueFunction T hFO) ∧
        ∀ m ≥ 1, OPIConverges T g m (valueFunction T hFO) :=
  ⟨fundamentalOptimalityHolds_of_isOmegaContinuous hReg hWP hOC,
    vfi_opi_hpi_converge_of_isOmegaContinuous hReg hWP hOC⟩

end OmegaContinuousOptimality

/-! ### 4. Finiteness and Order Stability -/

section FiniteADPOptimality
variable {σ V : Type*} [PartialOrder V]

/-- For a finite order-stable ADP and greedy selector `g`, the Howard iterates starting from any
`v ∈ bellmanSubsol T` stabilize in finitely many steps at a fixed point of `howardOp`. -/
private lemma exists_howardOp_stabilizes_of_isFiniteADP {T : σ → V →o V}
    (hFin : IsFiniteADP T) (hOS : IsADPOrderStable T) {g : V → σ} (hg : IsGreedySelector T g)
    {v : V} (hv : v ∈ bellmanSubsol T) :
    ∃ N : ℕ, howardOp T hOS.isWellPosed g ((howardOp T hOS.isWellPosed g)^[N] v) =
        (howardOp T hOS.isWellPosed g)^[N] v ∧
      ∀ n ≥ N, (howardOp T hOS.isWellPosed g)^[n] v = (howardOp T hOS.isWellPosed g)^[N] v := by
  let hWP := hOS.isWellPosed
  let H := howardOp T hWP g
  have hmono : Monotone (fun n : ℕ ↦ H^[n] v) :=
    monotone_iterate_howardOp hOS.isUpwardStable hg hv
  have : Finite (lifetimeValues T) := (hFin.finite_lifetimeValues hWP).to_subtype
  let u : ℕ → lifetimeValues T := fun n ↦
    ⟨H^[n + 1] v, by
      rw [Function.iterate_succ_apply']
      exact howardOp_mem_lifetimeValues hWP g (H^[n] v)⟩
  obtain ⟨i, j, hij, huij⟩ := Finite.exists_ne_map_eq_of_infinite u
  have hval : ∀ {a b : ℕ}, a < b → H^[a + 1] v = H^[b + 1] v →
      H (H^[a + 1] v) = H^[a + 1] v := by
    intro a b hab heq
    have h1 : H^[a + 1] v ≤ H^[a + 2] v := hmono (Nat.le_succ (a + 1))
    have h2 : H^[a + 2] v ≤ H^[b + 1] v := hmono (Nat.add_le_add_right hab 1)
    rw [← Function.iterate_succ_apply' H (a + 1) v]
    exact le_antisymm (h2.trans_eq heq.symm) h1
  have ⟨N, hN_fix⟩ : ∃ N : ℕ, H (H^[N] v) = H^[N] v := by
    rcases hij.lt_or_gt with hlt | hgt
    · exact ⟨i + 1, hval hlt (congrArg Subtype.val huij)⟩
    · exact ⟨j + 1, hval hgt (congrArg Subtype.val huij.symm)⟩
  refine ⟨N, hN_fix, fun n hn ↦ ?_⟩
  have hfp : Function.IsFixedPt H (H^[N] v) := hN_fix
  calc
    H^[n] v = H^[n - N + N] v := by rw [Nat.sub_add_cancel hn]
    _ = H^[n - N] (H^[N] v) := Function.iterate_add_apply H (n - N) N v
    _ = H^[N] v := hfp.iterate (n - N)

/-- On a nonempty partially ordered set `V`, every regular finite order-stable abstract dynamic
program satisfies the fundamental ADP optimality properties. -/
theorem fundamentalOptimalityHolds_of_isFiniteADP [Nonempty V] {T : σ → V →o V}
    (hReg : IsRegular T) (hFin : IsFiniteADP T) (hOS : IsADPOrderStable T) :
    FundamentalOptimalityHolds T hOS.isWellPosed := by
  let g := greedySelector T hReg
  have hg : IsGreedySelector T g := isGreedySelector_greedySelector hReg
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv_sub : policyValue T hOS.isWellPosed (g v₀) ∈ bellmanSubsol T :=
    lifetimeValues_subset_bellmanSubsol hReg (policyValue_mem_lifetimeValues hOS.isWellPosed (g v₀))
  obtain ⟨N, hN_fix, _⟩ := exists_howardOp_stabilizes_of_isFiniteADP hFin hOS hg hv_sub
  exact fundamentalOptimalityHolds_of_downwardStable hReg hOS.isDownwardStable
    ⟨_, satisfiesBellman_of_howardOp_fixed hOS.isWellPosed hg hN_fix⟩

/-- On a nonempty partially ordered set `V`, for every regular finite order-stable abstract dynamic
program and greedy selector `g`, Howard policy iteration converges in finitely many steps to the
optimal value function. -/
theorem hpiConvergesFinitely_of_isFiniteADP [Nonempty V] {T : σ → V →o V}
    (hReg : IsRegular T) (hFin : IsFiniteADP T) (hOS : IsADPOrderStable T)
    {g : V → σ} (hg : IsGreedySelector T g) :
    HPIConvergesFinitely T hOS.isWellPosed g
      (valueFunction T (fundamentalOptimalityHolds_of_isFiniteADP hReg hFin hOS)) := by
  let hFO := fundamentalOptimalityHolds_of_isFiniteADP hReg hFin hOS
  refine hpiConvergesFinitely_iff.mpr fun v hv ↦
    ⟨monotone_iterate_howardOp hOS.isUpwardStable hg hv, ?_⟩
  obtain ⟨N, hN_fix, hN_stab⟩ := exists_howardOp_stabilizes_of_isFiniteADP hFin hOS hg hv
  have hN_val : (howardOp T hOS.isWellPosed g)^[N] v = valueFunction T hFO :=
    (satisfiesBellman_iff_eq_valueFunction hFO).mp
      (satisfiesBellman_of_howardOp_fixed hOS.isWellPosed hg hN_fix)
  exact ⟨N, fun n hn ↦ (hN_stab n hn).trans hN_val⟩

/-- Order-theoretic HPI convergence corollary for a regular finite order-stable ADP on a nonempty
poset `V`. -/
theorem hpiConverges_of_isFiniteADP [Nonempty V] {T : σ → V →o V}
    (hReg : IsRegular T) (hFin : IsFiniteADP T) (hOS : IsADPOrderStable T)
    {g : V → σ} (hg : IsGreedySelector T g) :
    HPIConverges T hOS.isWellPosed g
      (valueFunction T (fundamentalOptimalityHolds_of_isFiniteADP hReg hFin hOS)) :=
  (hpiConvergesFinitely_of_isFiniteADP hReg hFin hOS hg).hpiConverges

/-- Combined optimality and finite-step HPI convergence for a regular finite order-stable abstract
dynamic program on a nonempty partially ordered set `V`. -/
theorem fundamentalOptimalityHolds_and_hpiConvergesFinitely_of_isFiniteADP [Nonempty V]
    {T : σ → V →o V} (hReg : IsRegular T) (hFin : IsFiniteADP T) (hOS : IsADPOrderStable T) :
    ∃ hFO : FundamentalOptimalityHolds T hOS.isWellPosed,
      ∀ (g : V → σ), IsGreedySelector T g →
        HPIConvergesFinitely T hOS.isWellPosed g (valueFunction T hFO) :=
  ⟨fundamentalOptimalityHolds_of_isFiniteADP hReg hFin hOS,
    fun _ hg ↦ hpiConvergesFinitely_of_isFiniteADP hReg hFin hOS hg⟩

end FiniteADPOptimality

section EmptyPosetSharpness

/-- Sharpness check on `V = Empty` and `σ = Empty` confirming necessity of `[Nonempty V]` in
`fundamentalOptimalityHolds_of_isFiniteADP`: `Empty.elim` is vacuously regular, well-posed, finite,
and order stable, yet `FundamentalOptimalityHolds` fails because `Empty` has no optimal value
element `vStar`. -/
theorem empty_adp_not_fundamentalOptimalityHolds :
    IsRegular (Empty.elim : Empty → Empty →o Empty) ∧
      IsWellPosed (Empty.elim : Empty → Empty →o Empty) ∧
      IsFiniteADP (Empty.elim : Empty → Empty →o Empty) ∧
      IsADPOrderStable (Empty.elim : Empty → Empty →o Empty) ∧
      ∀ hWP : IsWellPosed (Empty.elim : Empty → Empty →o Empty),
        ¬ FundamentalOptimalityHolds (Empty.elim : Empty → Empty →o Empty) hWP :=
  ⟨isRegular_iff.mpr fun v ↦ v.elim,
    isWellPosed_iff.mpr fun s ↦ s.elim,
    IsFiniteADP.of_finite Empty.elim,
    isADPOrderStable_iff.mpr fun s ↦ s.elim,
    fun _ hFO ↦ (fundamentalOptimalityHolds_iff.mp hFO).choose.elim⟩

end EmptyPosetSharpness

/-! ### 5. Countable Dedekind Completeness on Unbounded Spaces -/

section CountablyDedekindCompleteOptimality
variable {σ V : Type*} [PartialOrder V] [Order.IsCountablyDedekindComplete V]

/-- For a regular $\omega$-order continuous order-stable ADP that is bounded above on a countably
Dedekind complete poset `V`, the VFI sequence starting at any `v ∈ bellmanSubsol T` converges
monotonically in order to a fixed point of `bellmanOp`. -/
private lemma exists_vfi_limit_fixed_of_isCountablyDedekindComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hOC : IsADPOmegaContinuous T) (hOS : IsADPOrderStable T)
    (hBdd : IsADPBoundedAbove T) {v : V} (hv : v ∈ bellmanSubsol T) :
    ∃ vBar : V,
      Order.MonotoneTendsto (fun n : ℕ ↦ (bellmanOp T hReg.hasBellmanSup : V → V)^[n] v) vBar ∧
      bellmanOp T hReg.hasBellmanSup vBar = vBar := by
  let hSup := hReg.hasBellmanSup
  let hWP := hOS.isWellPosed
  let g₀ := greedySelector T hReg
  have hg₀ : IsGreedySelector T g₀ := isGreedySelector_greedySelector hReg
  obtain ⟨u, hu⟩ := isADPBoundedAbove_iff.mp hBdd
  have hsub_le_u : ∀ w ∈ bellmanSubsol T, w ≤ u := fun w hw ↦ by
    calc
      w ≤ howardOp T hWP g₀ w := le_howardOp_of_mem_bellmanSubsol hOS.isUpwardStable hg₀ hw
      _ = policyValue T hWP (g₀ w) := howardOp_apply T hWP g₀ w
      _ ≤ u := hOS.isDownwardStable.policyValue_le hWP (hu (g₀ w))
  have hmono := monotone_iterate_bellmanOp hSup hv
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ (bellmanOp T hSup : V → V)^[n] v) :=
    ⟨u, Set.forall_mem_range.mpr fun n ↦
      hsub_le_u _ (((mapsTo_bellmanOp_bellmanSubsol hSup).iterate n) hv)⟩
  obtain ⟨vBar, hvBar_mt⟩ := Order.exists_monotoneTendsto_of_monotone_bddAbove hmono hbdd
  have hBellOC := isOmegaContinuous_bellmanOp_of_isRegular hOC hReg
  have hcomp : ((bellmanOp T hSup : V → V) ∘ fun n ↦ (bellmanOp T hSup : V → V)^[n] v) =
      fun n ↦ (bellmanOp T hSup : V → V)^[n + 1] v :=
    funext fun n ↦ (Function.iterate_succ_apply' (bellmanOp T hSup : V → V) n v).symm
  have hBvBar_mt : Order.MonotoneTendsto
      (fun n ↦ (bellmanOp T hSup : V → V)^[n + 1] v) (bellmanOp T hSup vBar) :=
    hcomp ▸ Order.isOmegaContinuous_iff.mp hBellOC hvBar_mt
  exact ⟨vBar, hvBar_mt, hBvBar_mt.unique (hvBar_mt.add 1)⟩

/-- If a regular abstract dynamic program `T` on a countably Dedekind complete poset `V` is
$\omega$-order continuous, order stable, and bounded above, then the fundamental ADP optimality
properties hold. -/
theorem fundamentalOptimalityHolds_of_isCountablyDedekindComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hOC : IsADPOmegaContinuous T) (hOS : IsADPOrderStable T)
    (hBdd : IsADPBoundedAbove T) :
    FundamentalOptimalityHolds T hOS.isWellPosed := by
  obtain ⟨u, _⟩ := isADPBoundedAbove_iff.mp hBdd
  let s₀ := greedySelector T hReg u
  have hv₀ : policyValue T hOS.isWellPosed s₀ ∈ bellmanSubsol T :=
    lifetimeValues_subset_bellmanSubsol hReg (policyValue_mem_lifetimeValues hOS.isWellPosed s₀)
  obtain ⟨vBar, _, hvBar_fix⟩ :=
    exists_vfi_limit_fixed_of_isCountablyDedekindComplete hReg hOC hOS hBdd hv₀
  exact fundamentalOptimalityHolds_of_downwardStable_of_bellmanOp_eq hReg hOS.isDownwardStable
    ⟨vBar, hvBar_fix⟩

/-- Under countable Dedekind completeness of `V`, $\omega$-order continuity, order stability, and
boundedness above of a regular ADP `T`, VFI converges to the optimal value function. -/
theorem vfiConverges_of_isCountablyDedekindComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hOC : IsADPOmegaContinuous T) (hOS : IsADPOrderStable T)
    (hBdd : IsADPBoundedAbove T) :
    VFIConverges T hReg.hasBellmanSup
      (valueFunction T (fundamentalOptimalityHolds_of_isCountablyDedekindComplete
        hReg hOC hOS hBdd)) := by
  let hFO := fundamentalOptimalityHolds_of_isCountablyDedekindComplete hReg hOC hOS hBdd
  refine vfiConverges_iff.mpr fun v hv ↦ ?_
  obtain ⟨vBar, hvBar_mt, hvBar_fix⟩ :=
    exists_vfi_limit_fixed_of_isCountablyDedekindComplete hReg hOC hOS hBdd hv
  obtain rfl : vBar = valueFunction T hFO :=
    (bellmanOp_eq_iff_eq_valueFunction hFO hReg.hasBellmanSup).mp hvBar_fix
  exact hvBar_mt

/-- Under countable Dedekind completeness of `V`, $\omega$-order continuity, order stability, and
boundedness above of a regular ADP `T`, VFI, HPI, and `m`-step OPI (`1 ≤ m`) all converge to the
optimal value function. -/
theorem vfi_opi_hpi_converge_of_isCountablyDedekindComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hOC : IsADPOmegaContinuous T) (hOS : IsADPOrderStable T)
    (hBdd : IsADPBoundedAbove T) :
    VFIConverges T hReg.hasBellmanSup
        (valueFunction T (fundamentalOptimalityHolds_of_isCountablyDedekindComplete
          hReg hOC hOS hBdd)) ∧
      ∀ (g : V → σ), IsGreedySelector T g →
        HPIConverges T hOS.isWellPosed g
          (valueFunction T (fundamentalOptimalityHolds_of_isCountablyDedekindComplete
            hReg hOC hOS hBdd)) ∧
        ∀ m ≥ 1, OPIConverges T g m
          (valueFunction T (fundamentalOptimalityHolds_of_isCountablyDedekindComplete
            hReg hOC hOS hBdd)) := by
  let hFO := fundamentalOptimalityHolds_of_isCountablyDedekindComplete hReg hOC hOS hBdd
  have hVFI := vfiConverges_of_isCountablyDedekindComplete hReg hOC hOS hBdd
  have hvStar := isGreatest_valueFunction hFO
  refine ⟨hVFI, fun g hg ↦ ⟨?_, fun m hm ↦ ?_⟩⟩
  · exact hpiConverges_of_vfiConverges hOS.isUpwardStable hg hvStar hVFI
  · exact opiConverges_of_vfiConverges hOS.isUpwardStable hg hm hvStar hVFI

/-- Combined optimality and algorithmic convergence on a countably Dedekind complete poset `V`:
if a regular ADP `T` is $\omega$-order continuous, order stable, and bounded above, then the
fundamental ADP optimality properties hold and VFI, HPI, and `m`-step OPI (`1 ≤ m`) all converge
to the optimal value function. -/
theorem fundamentalOptimality_and_convergence_of_isCountablyDedekindComplete {T : σ → V →o V}
    (hReg : IsRegular T) (hOC : IsADPOmegaContinuous T) (hOS : IsADPOrderStable T)
    (hBdd : IsADPBoundedAbove T) :
    ∃ hFO : FundamentalOptimalityHolds T hOS.isWellPosed,
      VFIConverges T hReg.hasBellmanSup (valueFunction T hFO) ∧
      ∀ (g : V → σ), IsGreedySelector T g →
        HPIConverges T hOS.isWellPosed g (valueFunction T hFO) ∧
        ∀ m ≥ 1, OPIConverges T g m (valueFunction T hFO) :=
  ⟨fundamentalOptimalityHolds_of_isCountablyDedekindComplete hReg hOC hOS hBdd,
    vfi_opi_hpi_converge_of_isCountablyDedekindComplete hReg hOC hOS hBdd⟩

end CountablyDedekindCompleteOptimality

end Papers.arxiv_2308_02148

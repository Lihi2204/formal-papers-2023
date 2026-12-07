module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.BootstrapLowerProb

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bootstrap Percolation Clump Induction and Lower Bounds

This module completes the lower bound for threshold-$r$ cross-neighborhood bootstrap percolation
($2 \le r \le \rho$) under standard Lean axioms:

1. **Deterministic witness domination and Markov step bound**: every newly created $m$-clump at
   round $\ell + 1$ on a good history is accounted for by a valid configuration witness
   `(τ, pA, pB, W)` with bounded multiplicity per witness, yielding the one-step Markov bound
   `bpCompDeltaClumpCountD_prob_good_le`.
2. **Clump-count induction**: simultaneous induction over rounds
   $0 \le \ell \le \hat{m} + 1$ and all clump diameters $D \in \mathbb{N}$ proving
   $L_m^{(\ell)}(D) \le_{\mathrm{p}} \beta(m)$ and
   $\Delta L_m^{(\ell)}(D) \le_{\mathrm{p}} \beta(\max(m, \ell))$, specialized to $D = 3\rho$
   in `lemma_bp_lb_key`.
3. **Bootstrap lower bound**: stabilization of the comparison dynamics
   at round $\hat{m}$, periodic-boundary density convergence to $0$, box non-spanning
   $\mathbb{P}(B_n \text{ spanned}) \to 0$ for $p^{-(\gamma - 1)} \ll n \ll p^{-\gamma}$,
   hitting-time tail $\mathbb{P}(T \le t) \to 0$ for $t \ll p^{-\gamma}$, stochastic lower bound
   $T \gtrsim p^{-\gamma}$, and `IsLowerPower (bootstrapZeroSet r) ρ (bootstrapGamma r)`.

## Main declarations

- `Papers.arxiv_2305_04378.lemma_bp_lb_key_generalD`,
  `Papers.arxiv_2305_04378.lemma_bp_lb_key`.
- `Papers.arxiv_2305_04378.periodic_density_tendsto_zero_bootstrapZeroSet`,
  `Papers.arxiv_2305_04378.lemma_bp_lower_isBoxSpanned`,
  `Papers.arxiv_2305_04378.lemma_bp_lower_hitTime`,
  `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_bootstrapZeroSet`,
  `Papers.arxiv_2305_04378.isLowerPower_bootstrapZeroSet`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{lemma-bp-lb-key}` (lines 1275–1367): `lemma_bp_lb_key_generalD`, `lemma_bp_lb_key`.
- `\label{lemma-bp-lower}` (lines 1216–1220, 1369–1379):
  `periodic_density_tendsto_zero_bootstrapZeroSet`, `lemma_bp_lower_isBoxSpanned`,
  `lemma_bp_lower_hitTime`, `stochGe_crossOriginHitTime_bootstrapZeroSet`,
  `isLowerPower_bootstrapZeroSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Deterministic witness domination and one-step Markov bound -/

section OneStepMarkov

private lemma card_le_bootstrapMHat_of_no_clumps {r ρ n D ℓ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {dir : Bool} {S : Finset ℤ}
    (hno : #(periodicClumpsIn n D (bootstrapMHat r + 1)
      (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0)
    (hsub : S ⊆ bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, periodicDist n x y ≤ D) :
    #S ≤ bootstrapMHat r := by
  by_contra hgt
  have hge : bootstrapMHat r + 1 ≤ #S := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hT_sub_lines : T ⊆ bpMainLines dir (bpCompState r ρ n ξ₀ ℓ) := hTS.trans hsub
  have hT_ico : T ⊆ Finset.Ico (0 : ℤ) n := by
    have hst := bpCompState_subset_Ico r ρ n ξ₀ ℓ
    cases dir
    · rw [bpMainLines_def] at hT_sub_lines; exact hT_sub_lines.trans hst.2
    · rw [bpMainLines_def] at hT_sub_lines; exact hT_sub_lines.trans hst.1
  have hT_mem : T ∈ periodicClumpsIn n D (bootstrapMHat r + 1)
      (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ)) := by
    rw [mem_periodicClumpsIn, isPeriodicClump_def]
    exact ⟨hT_sub_lines, hT_ico, hTcard, fun x hx y hy ↦ hdiam x (hTS hx) y (hTS hy)⟩
  have hpos : 0 < #(periodicClumpsIn n D (bootstrapMHat r + 1)
      (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) := Finset.card_pos.mpr ⟨T, hT_mem⟩
  omega

private lemma exists_witness_of_new_clump {r ρ n D ℓ m : ℕ} (hn : 1 ≤ n)
    (hm_le : m ≤ bootstrapMHat r + 1) (dir : Bool) {ξ₀ : Set (ℤ × ℤ)}
    (hno_row : #(periodicClumpsIn n (bpRowDiam D ρ) (bootstrapMHat r + 1)
      (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0)
    (hno_col : #(periodicClumpsIn n (bpColDiam r ρ) (bootstrapMHat r + 1)
      (bpPerpLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0)
    {S : Finset ℤ}
    (hS : S ∈ periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ + 1))) \
      periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) :
    let h := bpCompHistory r ρ n ξ₀ ℓ
    let st := h (Fin.last ℓ)
    let stp := if hℓ : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
    ∃ τ : BpConfigType (bootstrapMHat r), bpValidType r ℓ m τ ∧
      ∃ pA ∈ bpLinePool n (bpRowDiam D ρ) τ.1.1.1 (τ.1.2 && decide (1 ≤ ℓ))
          (bpMainLines dir st) (bpMainLines dir stp),
      ∃ pB ∈ Fintype.piFinset (fun i : Fin τ.2.1.1 ↦
          bpLinePool n (bpColDiam r ρ) (τ.2.2.2 i).1 ((!τ.1.2) && decide (1 ≤ ℓ))
            (bpPerpLines dir st) (bpPerpLines dir stp)),
      ∃ W ∈ bpCompChoices r ρ n D dir τ.2.1.1 (fun i ↦ (τ.2.2.1 i).1) pA.1
          (fun i ↦ (pB i).1),
        ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
          (fun i ↦ (τ.2.2.2 i).1) W ∧
        S ∈ (periodicBall n (D + ρ) pA.1).powersetCard m := by
  classical
  intro h st stp
  have hst_eq : st = bpCompState r ρ n ξ₀ ℓ := by
    dsimp only [st, h]; rw [bpCompHistory_apply]; rfl
  have hstp_eq : stp = if 1 ≤ ℓ then bpCompState r ρ n ξ₀ (ℓ - 1) else (∅, ∅) := by
    dsimp only [stp, h]
    split_ifs with hℓ
    · rw [bpCompHistory_apply]
    · rfl
  rw [Finset.mem_sdiff, mem_periodicClumpsIn, mem_periodicClumpsIn] at hS
  obtain ⟨⟨hS_sub', hS_clump⟩, hS_not_old⟩ := hS
  obtain ⟨hS_ico, hS_card, hS_diam⟩ := (isPeriodicClump_def n D m S).mp hS_clump
  have hS_not_sub : ¬ S ⊆ bpMainLines dir st := fun hsub ↦
    hS_not_old ⟨hst_eq ▸ hsub, hS_clump⟩
  let S_new : Finset ℤ := S \ bpMainLines dir st
  have hS_new_ne : S_new.Nonempty := Finset.sdiff_nonempty.mpr hS_not_sub
  let A : Finset ℤ := (bpMainLines dir st).filter fun c ↦ ∃ s ∈ S, periodicDist n c s ≤ ρ
  let a : ℕ := #A
  have hA_sub : A ⊆ bpMainLines dir st := Finset.filter_subset _ _
  have hA_diam : ∀ x ∈ A, ∀ y ∈ A, periodicDist n x y ≤ bpRowDiam D ρ := by
    intro x hx y hy
    obtain ⟨_, sx, hsx, hdx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, sy, hsy, hdy⟩ := Finset.mem_filter.mp hy
    have h1 := periodicDist_triangle hn x sx y
    have h2 := periodicDist_triangle hn sx sy y
    have hd_s := hS_diam sx hsx sy hsy
    rw [periodicDist_symm n y sy] at hdy
    rw [bpRowDiam_def]
    omega
  have ha_le : a ≤ bootstrapMHat r :=
    card_le_bootstrapMHat_of_no_clumps hno_row (hst_eq ▸ hA_sub) hA_diam
  have hS_old_sub_A : S ∩ bpMainLines dir st ⊆ A := by
    intro s hs
    rw [Finset.mem_inter] at hs
    exact Finset.mem_filter.mpr ⟨hs.2, s, hs.1, by simp⟩
  have hspec := bpTriggers_dir_spec r ρ n ξ₀ ℓ dir
  have hS_new_sub : S_new ⊆ bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ + 1)) \
      bpMainLines dir (bpCompState r ρ n ξ₀ ℓ) := fun c hc ↦ by
    rw [Finset.mem_sdiff] at hc ⊢
    exact ⟨hS_sub' hc.1, hst_eq ▸ hc.2⟩
  have hex_trig : ∀ c ∈ S_new, ∃ v ∈ bpCompTriggers r ρ n ξ₀ ℓ, bpMainCoord dir v = c := by
    intro c hc
    have hmem := hS_new_sub hc
    rw [hspec.1, Finset.mem_image] at hmem
    exact hmem
  choose v_of hv_spec using hex_trig
  let V_full : Finset (ℤ × ℤ) := S_new.attach.image fun c ↦ v_of c.1 c.2
  have hV_full_sub_T : V_full ⊆ bpCompTriggers r ρ n ξ₀ ℓ := by
    intro v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hv_spec c.1 c.2).1
  have hV_full_main : ∀ v ∈ V_full, bpMainCoord dir v ∈ S_new := by
    intro v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    rw [(hv_spec c.1 c.2).2]; exact c.2
  have hV_full_card : #V_full = #S_new := by
    have hinj : Set.InjOn (fun c : {x // x ∈ S_new} ↦ v_of c.1 c.2) (S_new.attach : Set _) := by
      intro c₁ _ c₂ _ heq
      have h1 := (hv_spec c₁.1 c₁.2).2
      have h2 := (hv_spec c₂.1 c₂.2).2
      exact Subtype.ext (h1.symm.trans ((congrArg (bpMainCoord dir) heq).trans h2))
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hm_le_aV : m ≤ a + #V_full := by
    have hpart : #(S ∩ bpMainLines dir st) + #S_new = #S := Finset.card_inter_add_card_sdiff _ _
    have hleA : #(S ∩ bpMainLines dir st) ≤ a := Finset.card_le_card hS_old_sub_A
    omega
  let k : ℕ := min #V_full (bootstrapMHat r + 1 - a)
  have hk1 : 1 ≤ k := by
    have hpos : 1 ≤ #V_full := by rw [hV_full_card]; exact Finset.card_pos.mpr hS_new_ne
    omega
  have hak_ge_m : m ≤ a + k := by dsimp only [k]; omega
  have hak_le : a + k ≤ bootstrapMHat r + 1 := by dsimp only [k]; omega
  obtain ⟨V, hV_sub, hV_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left #V_full (bootstrapMHat r + 1 - a))
  have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hV_sub_T : V ⊆ bpCompTriggers r ρ n ξ₀ ℓ := hV_sub.trans hV_full_sub_T
  have hV_main_S : ∀ v ∈ V, bpMainCoord dir v ∈ S := fun v hv ↦
    (Finset.mem_sdiff.mp (hV_full_main v (hV_sub hv))).1
  have hA_ico : A ⊆ Finset.Ico (0 : ℤ) n := by
    have hst_ico := bpCompState_subset_Ico r ρ n ξ₀ ℓ
    have hA' : A ⊆ bpMainLines dir (bpCompState r ρ n ξ₀ ℓ) := hst_eq ▸ hA_sub
    cases dir
    · rw [bpMainLines_def] at hA'; exact hA'.trans hst_ico.2
    · rw [bpMainLines_def] at hA'; exact hA'.trans hst_ico.1
  have hA_clump : IsPeriodicClump n (bpRowDiam D ρ) a A :=
    (isPeriodicClump_def _ _ _ _).mpr ⟨hA_ico, rfl, hA_diam⟩
  let isNewMain : Bool :=
    decide (1 ≤ ℓ ∧ 1 ≤ a ∧ A ∉ periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir stp))
  have hnewMain_true : isNewMain = true → 1 ≤ ℓ ∧ 1 ≤ a := fun ht ↦ by
    have h' := of_decide_eq_true ht; exact ⟨h'.1, h'.2.1⟩
  have hA_in_stp : isNewMain = false → 1 ≤ ℓ → A ⊆ bpMainLines dir stp := by
    intro hf hℓ1
    by_cases ha0 : a = 0
    · have hA_emp : A = ∅ := Finset.card_eq_zero.mp ha0
      rw [hA_emp]; exact Finset.empty_subset _
    · have hnot : ¬ (1 ≤ ℓ ∧ 1 ≤ a ∧
          A ∉ periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir stp)) :=
        of_decide_eq_false hf
      have hmem : A ∈ periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir stp) := by
        by_contra hnm; exact hnot ⟨hℓ1, by omega, hnm⟩
      exact (mem_periodicClumpsIn.mp hmem).1
  have ⟨v₀, hv₀⟩ := hV_ne
  let y₀ : ℤ := if ha0 : a = 0 then bpMainCoord dir v₀ else bpAnchor A
  let pA : ℤ × Finset ℤ := (y₀, A)
  have hpA_mem : pA ∈ bpLinePool n (bpRowDiam D ρ) a (isNewMain && decide (1 ≤ ℓ))
      (bpMainLines dir st) (bpMainLines dir stp) := by
    by_cases ha0 : a = 0
    · have hA_emp : A = ∅ := Finset.card_eq_zero.mp ha0
      have hy0 : y₀ ∈ Finset.Ico (0 : ℤ) n := by
        simp only [y₀, ha0, ↓reduceDIte]
        exact hS_ico (hV_main_S v₀ hv₀)
      rw [ha0, bpLinePool_zero, Finset.mem_image]
      exact ⟨y₀, hy0, Prod.ext rfl hA_emp.symm⟩
    · rw [bpLinePool_pos ha0, Finset.mem_image]
      refine ⟨A, ?_, by simp [pA, y₀, ha0]⟩
      cases hnm : isNewMain
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mem_periodicClumpsIn]
        exact ⟨hA_sub, hA_clump⟩
      · have h' := of_decide_eq_true hnm
        simp only [Bool.true_and, h'.1, decide_true, ↓reduceIte, Finset.mem_sdiff,
          mem_periodicClumpsIn]
        exact ⟨⟨hA_sub, hA_clump⟩, fun hc ↦ h'.2.2 (mem_periodicClumpsIn.mpr hc)⟩
  have hS_sub_ball : S ⊆ periodicBall n (D + ρ) pA.1 := by
    intro s hs
    rw [mem_periodicBall]
    refine ⟨Finset.mem_Ico.mp (hS_ico hs), ?_⟩
    by_cases ha0 : a = 0
    · have hy0 : pA.1 = bpMainCoord dir v₀ := by simp [pA, y₀, ha0]
      rw [hy0]
      exact (hS_diam s hs (bpMainCoord dir v₀) (hV_main_S v₀ hv₀)).trans (Nat.le_add_right D ρ)
    · have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)
      have hy0_mem : pA.1 ∈ A := by
        have hy0 : pA.1 = bpAnchor A := by simp [pA, y₀, ha0]
        rw [hy0]; exact bpAnchor_mem hA_ne
      obtain ⟨_, s₀, hs₀, hdy⟩ := Finset.mem_filter.mp hy0_mem
      have htri := periodicDist_triangle hn s s₀ pA.1
      rw [periodicDist_symm n s₀ pA.1] at htri
      have hd1 := hS_diam s hs s₀ hs₀
      omega
  obtain ⟨q, W, hq1, hq_le_V, hW_ne, hW_uni, hW_sep, hW_diam⟩ :=
    exists_comp_partition (ρ := ρ) hn dir V hV_ne
  have hW_sub_V : ∀ i, W i ⊆ V := fun i x hx ↦
    hW_uni ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hW_disj : Pairwise (Function.onFun Disjoint W) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    have hgt := hW_sep i j hij v hvi v hvj
    simp at hgt
  have hsum_W : ∑ i : Fin q, #(W i) = k := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hW_disj hij), hW_uni, hV_card]
  have hW_card_le : ∀ i, #(W i) ≤ bootstrapMHat r + 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le #(W j)) (Finset.mem_univ i)).trans (by omega)
  have hW_card_ge1 : ∀ i, 1 ≤ #(W i) := fun i ↦ Finset.card_pos.mpr (hW_ne i)
  let B : Fin q → Finset ℤ := fun i ↦
    (bpPerpLines dir st).filter fun d ↦ ∃ w ∈ W i, periodicDist n d (bpPerpCoord dir w) ≤ ρ
  let b : Fin q → ℕ := fun i ↦ #(B i)
  have hB_sub : ∀ i, B i ⊆ bpPerpLines dir st := fun i ↦ Finset.filter_subset _ _
  have hB_diam : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, periodicDist n x y ≤ bpColDiam r ρ := by
    intro i x hx y hy
    obtain ⟨_, wx, hwx, hdx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, wy, hwy, hdy⟩ := Finset.mem_filter.mp hy
    have h1 := periodicDist_triangle hn x (bpPerpCoord dir wx) y
    have h2 := periodicDist_triangle hn (bpPerpCoord dir wx) (bpPerpCoord dir wy) y
    have hdw := hW_diam i wx hwx wy hwy
    rw [periodicDist_symm n y (bpPerpCoord dir wy)] at hdy
    have hsi := hW_card_le i
    have hsi1 := hW_card_ge1 i
    rw [bpColDiam_def]
    have hmul : 2 * (#(W i) - 1) * ρ + ρ + ρ = 2 * #(W i) * ρ := by
      have : #(W i) - 1 + 1 = #(W i) := Nat.sub_add_cancel hsi1
      calc
        2 * (#(W i) - 1) * ρ + ρ + ρ = 2 * (#(W i) - 1 + 1) * ρ := by ring
        _ = 2 * #(W i) * ρ := by rw [this]
    have hmul_le : 2 * #(W i) * ρ ≤ 2 * (bootstrapMHat r + 1) * ρ :=
      Nat.mul_le_mul_right ρ (Nat.mul_le_mul_left 2 hsi)
    omega
  have hb_le : ∀ i, b i ≤ bootstrapMHat r := fun i ↦ by
    have hno_col' : #(periodicClumpsIn n (bpColDiam r ρ) (bootstrapMHat r + 1)
        (bpMainLines (!dir) (bpCompState r ρ n ξ₀ ℓ))) = 0 := by
      cases dir <;> simpa [bpMainLines_def, bpPerpLines_def] using hno_col
    have hB_sub' : B i ⊆ bpMainLines (!dir) (bpCompState r ρ n ξ₀ ℓ) := by
      have h1 := hB_sub i
      rw [hst_eq] at h1
      cases dir <;> simpa [bpMainLines_def, bpPerpLines_def] using h1
    exact card_le_bootstrapMHat_of_no_clumps hno_col' hB_sub' (hB_diam i)
  have hB_ico : ∀ i, B i ⊆ Finset.Ico (0 : ℤ) n := fun i ↦ by
    have hst_ico := bpCompState_subset_Ico r ρ n ξ₀ ℓ
    have hB' : B i ⊆ bpPerpLines dir (bpCompState r ρ n ξ₀ ℓ) := hst_eq ▸ hB_sub i
    cases dir
    · rw [bpPerpLines_def] at hB'; exact hB'.trans hst_ico.1
    · rw [bpPerpLines_def] at hB'; exact hB'.trans hst_ico.2
  have hB_clump : ∀ i, IsPeriodicClump n (bpColDiam r ρ) (b i) (B i) := fun i ↦
    (isPeriodicClump_def _ _ _ _).mpr ⟨hB_ico i, rfl, hB_diam i⟩
  have hB_new_if : isNewMain = false → 1 ≤ ℓ → ∀ i,
      1 ≤ b i ∧ B i ∉ periodicClumpsIn n (bpColDiam r ρ) (b i) (bpPerpLines dir stp) := by
    intro hf hℓ1 i
    obtain ⟨w, hw⟩ := hW_ne i
    have hw_T : w ∈ bpCompTriggers r ρ n ξ₀ ℓ := hV_sub_T (hW_sub_V i hw)
    have hmain_old : bpMainLines dir (bpCompState r ρ n ξ₀ ℓ) ∩
        periodicBall n ρ (bpMainCoord dir w) ⊆
        bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ - 1)) := by
      intro c hc
      rw [Finset.mem_inter, mem_periodicBall] at hc
      have hcA : c ∈ A := Finset.mem_filter.mpr
        ⟨hst_eq.symm ▸ hc.1, bpMainCoord dir w, hV_main_S w (hW_sub_V i hw), hc.2.2⟩
      have hsub_stp := hA_in_stp hf hℓ1
      rw [hstp_eq] at hsub_stp
      simp only [hℓ1, ↓reduceIte] at hsub_stp
      exact hsub_stp hcA
    have hℓ_eq : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ1
    obtain ⟨d, hd_mem, hd_dist⟩ := exists_new_perp_of_no_new_main hn dir
      (hℓ_eq.symm ▸ hw_T) (hℓ_eq.symm ▸ hmain_old)
    rw [hℓ_eq, Finset.mem_sdiff] at hd_mem
    have hd_B : d ∈ B i := Finset.mem_filter.mpr
      ⟨hst_eq.symm ▸ hd_mem.1, w, hw, hd_dist⟩
    refine ⟨Finset.card_pos.mpr ⟨d, hd_B⟩, fun hcl ↦ ?_⟩
    have hd_stp : d ∈ bpPerpLines dir stp := (mem_periodicClumpsIn.mp hcl).1 hd_B
    rw [hstp_eq] at hd_stp
    simp only [hℓ1, ↓reduceIte] at hd_stp
    exact hd_mem.2 hd_stp
  let x₀ : Fin q → ℤ := fun i ↦
    if hb0 : b i = 0 then bpPerpCoord dir (Classical.choose (hW_ne i)) else bpAnchor (B i)
  let pB : Fin q → ℤ × Finset ℤ := fun i ↦ (x₀ i, B i)
  have hpB_mem : ∀ i, pB i ∈ bpLinePool n (bpColDiam r ρ) (b i) ((!isNewMain) && decide (1 ≤ ℓ))
      (bpPerpLines dir st) (bpPerpLines dir stp) := fun i ↦ by
    by_cases hb0 : b i = 0
    · have hB_emp : B i = ∅ := Finset.card_eq_zero.mp hb0
      have hx0 : x₀ i ∈ Finset.Ico (0 : ℤ) n := by
        simp only [x₀, hb0, ↓reduceDIte]
        have hw_box := (hspec.2.1 _ (hV_sub_T (hW_sub_V i (Classical.choose_spec (hW_ne i))))).1
        rw [mem_latticeBox2D] at hw_box
        cases dir
        · rw [bpPerpCoord_def]; exact Finset.mem_Ico.mpr hw_box.2
        · rw [bpPerpCoord_def]; exact Finset.mem_Ico.mpr hw_box.1
      rw [hb0, bpLinePool_zero, Finset.mem_image]
      exact ⟨x₀ i, hx0, Prod.ext rfl hB_emp.symm⟩
    · rw [bpLinePool_pos hb0, Finset.mem_image]
      refine ⟨B i, ?_, by simp [pB, x₀, hb0]⟩
      cases hnm : isNewMain
      · by_cases hℓ1 : 1 ≤ ℓ
        · simp only [Bool.not_false, Bool.true_and, hℓ1, decide_true, ↓reduceIte,
            Finset.mem_sdiff, mem_periodicClumpsIn]
          exact ⟨⟨hB_sub i, hB_clump i⟩, fun hc ↦
            (hB_new_if hnm hℓ1 i).2 (mem_periodicClumpsIn.mpr hc)⟩
        · simp only [Bool.not_false, Bool.true_and, hℓ1, decide_false, Bool.false_eq_true,
            ↓reduceIte, mem_periodicClumpsIn]
          exact ⟨hB_sub i, hB_clump i⟩
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          mem_periodicClumpsIn]
        exact ⟨hB_sub i, hB_clump i⟩
  have hW_in_choices : W ∈ bpCompChoices r ρ n D dir q (fun i ↦ #(W i)) pA.1
      (fun i ↦ (pB i).1) := by
    rw [mem_bpCompChoices]
    refine ⟨fun i ↦ ⟨fun w hw ↦ ?_, rfl⟩, fun i j hij u hu w hw ↦ ?_⟩
    · rw [mem_bpGeomBox]
      have hw_box := (hspec.2.1 w (hV_sub_T (hW_sub_V i hw))).1
      have hw_main_ball : bpMainCoord dir w ∈ periodicBall n (D + ρ) pA.1 :=
        hS_sub_ball (hV_main_S w (hW_sub_V i hw))
      have hw_perp_ball : bpPerpCoord dir w ∈ periodicBall n ((2 * bootstrapMHat r + 1) * ρ)
          (pB i).1 := by
        rw [mem_periodicBall]
        refine ⟨?_, ?_⟩
        · rw [mem_latticeBox2D] at hw_box
          cases dir
          · rw [bpPerpCoord_def]; exact hw_box.2
          · rw [bpPerpCoord_def]; exact hw_box.1
        · by_cases hb0 : b i = 0
          · have hx0 : (pB i).1 = bpPerpCoord dir (Classical.choose (hW_ne i)) := by
              simp [pB, x₀, hb0]
            rw [hx0]
            have hdw := hW_diam i w hw _ (Classical.choose_spec (hW_ne i))
            have hsi := hW_card_le i
            have hle : 2 * (#(W i) - 1) ≤ 2 * bootstrapMHat r + 1 := by omega
            exact hdw.trans (Nat.mul_le_mul_right ρ hle)
          · have hB_ne : (B i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
            have hx0_mem : (pB i).1 ∈ B i := by
              have hx0 : (pB i).1 = bpAnchor (B i) := by simp [pB, x₀, hb0]
              rw [hx0]; exact bpAnchor_mem hB_ne
            obtain ⟨_, w₀, hw₀, hdx⟩ := Finset.mem_filter.mp hx0_mem
            have htri := periodicDist_triangle hn (bpPerpCoord dir w) (bpPerpCoord dir w₀) (pB i).1
            rw [periodicDist_symm n (bpPerpCoord dir w₀) (pB i).1] at htri
            have hdw := hW_diam i w hw w₀ hw₀
            have hsi := hW_card_le i
            have h1 : 2 * (#(W i) - 1) * ρ + ρ = (2 * (#(W i) - 1) + 1) * ρ := by ring
            have h2 : 2 * (#(W i) - 1) + 1 ≤ 2 * bootstrapMHat r + 1 := by omega
            calc
              periodicDist n (bpPerpCoord dir w) (pB i).1
                ≤ 2 * (#(W i) - 1) * ρ + ρ := htri.trans (Nat.add_le_add hdw hdx)
              _ = (2 * (#(W i) - 1) + 1) * ρ := h1
              _ ≤ (2 * bootstrapMHat r + 1) * ρ := Nat.mul_le_mul_right ρ h2
      exact ⟨(bpMainCoord dir w, bpPerpCoord dir w),
        Finset.mem_product.mpr ⟨hw_main_ball, hw_perp_ball⟩, bpMkVertex_coords dir w⟩
    · have hsep := hW_sep i j hij u hu w hw
      refine ⟨fun hmeq ↦ ?_, hsep⟩
      have huw : u = w := hspec.2.2.1 u (hV_sub_T (hW_sub_V i hu))
        w (hV_sub_T (hW_sub_V j hw)) hmeq
      subst huw; simp at hsep
  have htrig : ξ₀ ∈ bpTrigEvent r ρ n a st (fun i ↦ #(W i)) b W := by
    rw [mem_bpTrigEvent]
    intro i
    have hcard_ge : bpReqBlack r a (b i) #(W i) ≤
        #((bpCompNonBlueNhd ρ n st (W i)).filter fun y ↦ y ∈ ξ₀) := by
      have hspec_w : ∀ v ∈ W i, v ∈ latticeBox2D n ∧ bpMainCoord dir v ∉ bpMainLines dir st ∧
          bpPerpCoord dir v ∉ bpPerpLines dir st ∧ bpCompHasEnoughNb r ρ n st.1 st.2 ξ₀ v :=
        fun v hv ↦ by
          have hvT := hspec.2.1 v (hV_sub_T (hW_sub_V i hv))
          rw [hst_eq]
          exact hvT
      have hreq := bpReqBlack_le_card_black_inter (a := a) (b := b i) hn dir st
        (fun v hv ↦ (hspec_w v hv).1)
        (fun v hv ↦ (hspec_w v hv).2.1)
        (fun v hv ↦ (hspec_w v hv).2.2.1)
        (fun v hv ↦ (hspec_w v hv).2.2.2)
        (fun v hv w hw hmeq ↦ hspec.2.2.1 v (hV_sub_T (hW_sub_V i hv))
          w (hV_sub_T (hW_sub_V i hw)) hmeq)
        (fun v hv w hw hpeq ↦ hspec.2.2.2 v (hV_sub_T (hW_sub_V i hv))
          w (hV_sub_T (hW_sub_V i hw)) hpeq)
        (fun v hv ↦ Finset.card_le_card (s := bpMainLines dir st ∩
            periodicBall n ρ (bpMainCoord dir v)) (t := A) fun c hc ↦ by
          rw [Finset.mem_inter, mem_periodicBall] at hc
          exact Finset.mem_filter.mpr ⟨hc.1, bpMainCoord dir v, hV_main_S v (hW_sub_V i hv),
            hc.2.2⟩)
        (fun v hv ↦ Finset.card_le_card (s := bpPerpLines dir st ∩
            periodicBall n ρ (bpPerpCoord dir v)) (t := B i) fun d hd ↦ by
          rw [Finset.mem_inter, mem_periodicBall] at hd
          exact Finset.mem_filter.mpr ⟨hd.1, v, hv, hd.2.2⟩)
      convert hreq using 2
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcard_ge
    refine ⟨U, hU_sub.trans (Finset.filter_subset _ _), hU_card, fun y hy ↦ ?_⟩
    exact (Finset.mem_filter.mp (hU_sub hy)).2
  let τ : BpConfigType (bootstrapMHat r) :=
    ((⟨a, by omega⟩, isNewMain),
      ⟨⟨q, by omega⟩,
        (fun i ↦ ⟨#(W i), by have := hW_card_le i; omega⟩,
         fun i ↦ ⟨b i, by have := hb_le i; omega⟩)⟩)
  refine ⟨τ, ?_, pA, hpA_mem, pB, Fintype.mem_piFinset.mpr hpB_mem, W, hW_in_choices, htrig,
    Finset.mem_powersetCard.mpr ⟨hS_sub_ball, hS_card⟩⟩
  rw [bpValidType_def]
  exact ⟨hq1, hW_card_ge1, by simpa [τ, hsum_W] using hak_ge_m,
    by simpa [τ, hsum_W] using hak_le, hnewMain_true,
    fun hf hℓ1 i ↦ (hB_new_if hf hℓ1 i).1⟩

private lemma card_new_clumps_dir_le_sum_bpTypeCount {r ρ n D ℓ m : ℕ}
    [DecidablePred (bpValidType r ℓ m)] (hn : 1 ≤ n)
    (hm_le : m ≤ bootstrapMHat r + 1) (dir : Bool) {ξ₀ : Set (ℤ × ℤ)}
    (hno_row : #(periodicClumpsIn n (bpRowDiam D ρ) (bootstrapMHat r + 1)
      (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0)
    (hno_col : #(periodicClumpsIn n (bpColDiam r ρ) (bootstrapMHat r + 1)
      (bpPerpLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0) :
    let h := bpCompHistory r ρ n ξ₀ ℓ
    (#(periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ + 1))) \
        periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) : ℝ) ≤
      ((2 * (D + ρ) + 1 : ℝ) ^ (bootstrapMHat r + 1)) *
        ∑ τ ∈ Finset.univ.filter (bpValidType r ℓ m), bpTypeCount r ρ n D ℓ dir h τ ξ₀ := by
  classical
  intro h
  let newC := periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ + 1))) \
    periodicClumpsIn n D m (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))
  let st := h (Fin.last ℓ)
  let stp := if hℓ : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
  let M : ℕ := (2 * (D + ρ) + 1) ^ (bootstrapMHat r + 1)
  let validTypes : Finset (BpConfigType (bootstrapMHat r)) :=
    Finset.univ.filter (bpValidType r ℓ m)
  let mainP : BpConfigType (bootstrapMHat r) → Finset (ℤ × Finset ℤ) := fun τ ↦
    bpLinePool n (bpRowDiam D ρ) τ.1.1.1 (τ.1.2 && decide (1 ≤ ℓ))
      (bpMainLines dir st) (bpMainLines dir stp)
  let perpP : (τ : BpConfigType (bootstrapMHat r)) → Fin τ.2.1.1 → Finset (ℤ × Finset ℤ) :=
    fun τ i ↦ bpLinePool n (bpColDiam r ρ) (τ.2.2.2 i).1 ((!τ.1.2) && decide (1 ≤ ℓ))
      (bpPerpLines dir st) (bpPerpLines dir stp)
  let choices : (τ : BpConfigType (bootstrapMHat r)) → (ℤ × Finset ℤ) →
      (Fin τ.2.1.1 → ℤ × Finset ℤ) → Finset (Fin τ.2.1.1 → Finset (ℤ × ℤ)) :=
    fun τ pA pB ↦ bpCompChoices r ρ n D dir τ.2.1.1 (fun i ↦ (τ.2.2.1 i).1) pA.1
      (fun i ↦ (pB i).1)
  have hcover : newC ⊆ validTypes.biUnion fun τ ↦
      (mainP τ).biUnion fun pA ↦
      (Fintype.piFinset (perpP τ)).biUnion fun pB ↦
      ((choices τ pA pB).filter fun W ↦
        ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
          (fun i ↦ (τ.2.2.2 i).1) W).biUnion fun _W ↦
      (periodicBall n (D + ρ) pA.1).powersetCard m := by
    intro S hS
    obtain ⟨τ, hτ, pA, hpA, pB, hpB, W, hW, htrig, hS_ball⟩ :=
      exists_witness_of_new_clump hn hm_le dir hno_row hno_col hS
    rw [Finset.mem_biUnion]; refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, ?_⟩
    rw [Finset.mem_biUnion]; refine ⟨pA, hpA, ?_⟩
    rw [Finset.mem_biUnion]; refine ⟨pB, hpB, ?_⟩
    rw [Finset.mem_biUnion]; refine ⟨W, Finset.mem_filter.mpr ⟨hW, htrig⟩, hS_ball⟩
  have hball_card : ∀ y : ℤ, #((periodicBall n (D + ρ) y).powersetCard m) ≤ M := fun y ↦ by
    rw [Finset.card_powersetCard]
    calc
      (#(periodicBall n (D + ρ) y)).choose m
        ≤ #(periodicBall n (D + ρ) y) ^ m := Nat.choose_le_pow _ _
      _ ≤ (2 * (D + ρ) + 1) ^ m := Nat.pow_le_pow_left (card_periodicBall_le _ _ _) m
      _ ≤ (2 * (D + ρ) + 1) ^ (bootstrapMHat r + 1) :=
          Nat.pow_le_pow_right (by omega) hm_le
  have hnat : #newC ≤ M * ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ,
      ∑ pB ∈ Fintype.piFinset (perpP τ),
      #((choices τ pA pB).filter fun W ↦
        ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
          (fun i ↦ (τ.2.2.2 i).1) W) := by
    calc
      #newC ≤ ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ, ∑ pB ∈ Fintype.piFinset (perpP τ),
          ∑ _W ∈ (choices τ pA pB).filter (fun W ↦
            ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
              (fun i ↦ (τ.2.2.2 i).1) W),
          #((periodicBall n (D + ρ) pA.1).powersetCard m) :=
            (Finset.card_le_card hcover).trans <|
              Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ ↦
              Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ ↦
              Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ ↦
              Finset.card_biUnion_le
      _ ≤ ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ, ∑ pB ∈ Fintype.piFinset (perpP τ),
          ∑ _W ∈ (choices τ pA pB).filter (fun W ↦
            ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
              (fun i ↦ (τ.2.2.2 i).1) W), M :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun pA _ ↦
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hball_card pA.1
      _ = M * ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ, ∑ pB ∈ Fintype.piFinset (perpP τ),
          #((choices τ pA pB).filter fun W ↦
            ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
              (fun i ↦ (τ.2.2.2 i).1) W) := by
            simp only [Finset.sum_const, smul_eq_mul, Finset.mul_sum, mul_comm _ M]
  have hcast : (#newC : ℝ) ≤ (M : ℝ) * ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ,
      ∑ pB ∈ Fintype.piFinset (perpP τ),
      (#((choices τ pA pB).filter fun W ↦
        ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
          (fun i ↦ (τ.2.2.2 i).1) W) : ℝ) := by
    exact_mod_cast hnat
  have hsum_eq : ∀ τ ∈ validTypes,
      (∑ pA ∈ mainP τ, ∑ pB ∈ Fintype.piFinset (perpP τ),
        (#((choices τ pA pB).filter fun W ↦
          ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
            (fun i ↦ (τ.2.2.2 i).1) W) : ℝ)) =
      bpTypeCount r ρ n D ℓ dir h τ ξ₀ := fun τ _ ↦ by
    rw [bpTypeCount_def]
    refine Finset.sum_congr rfl fun pA _ ↦ Finset.sum_congr rfl fun pB _ ↦ ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hM_cast : (M : ℝ) = (2 * (D + ρ) + 1 : ℝ) ^ (bootstrapMHat r + 1) := by
    dsimp only [M]; push_cast; rfl
  rw [← hM_cast]
  calc
    (#newC : ℝ) ≤ (M : ℝ) * ∑ τ ∈ validTypes, ∑ pA ∈ mainP τ, ∑ pB ∈ Fintype.piFinset (perpP τ),
        (#((choices τ pA pB).filter fun W ↦
          ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
            (fun i ↦ (τ.2.2.2 i).1) W) : ℝ) := hcast
    _ = (M : ℝ) * ∑ τ ∈ validTypes, bpTypeCount r ρ n D ℓ dir h τ ξ₀ := by
        rw [Finset.sum_congr rfl hsum_eq]

private noncomputable def bpStepConst (r ρ D : ℕ) : ℝ :=
  2 * ((2 * (D + ρ) + 1 : ℝ) ^ (bootstrapMHat r + 1)) *
    ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) * bpPerTypeConst r ρ D

private lemma bpStepConst_pos (r ρ D : ℕ) : 0 < bpStepConst r ρ D := by
  have hpt := bpPerTypeConst_pos r ρ D
  dsimp only [bpStepConst]
  positivity

private lemma measurableSet_bpCompDeltaClumpCountD_ge (r ρ n D ℓ m : ℕ) (c : ℝ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | c ≤ (bpCompDeltaClumpCountD r ρ n D ξ₀ ℓ m : ℝ)} := by
  refine measurableSet_of_congr_box (n := n) fun ξ₀ ξ₀' hcongr ↦ ?_
  have h1 := bpCompState_congr_box (r := r) (ρ := ρ) hcongr ℓ
  have h2 := bpCompState_congr_box (r := r) (ρ := ρ) hcongr (ℓ - 1)
  have heq : bpCompDeltaClumpCountD r ρ n D ξ₀ ℓ m = bpCompDeltaClumpCountD r ρ n D ξ₀' ℓ m := by
    rw [bpCompDeltaClumpCountD_def, bpCompDeltaClumpCountD_def]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [bpCompClumpCountD_zero_m]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [bpCompClumpCountD_pos_m hm1, bpCompClumpCountD_pos_m hm1,
        bpCompClumpCountD_pos_m hm1, bpCompClumpCountD_pos_m hm1, h1, h2]
  simp only [Set.mem_ofPred_eq, heq]

/-- One-step Markov upper bound on the probability that $\Delta L_m^{(\ell + 1)}(D) \ge \varepsilon
p^{-\alpha}$ jointly with `IsGoodBpHistory` at round $\ell$. -/
private lemma bpCompDeltaClumpCountD_prob_good_le {r ρ n D ℓ m : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hm1 : 1 ≤ m) (hm_le : m ≤ bootstrapMHat r + 1) (hℓ : ℓ ≤ bootstrapMHat r)
    {p : unitInterval} (hp : 0 < (p : ℝ)) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {α : ℝ} (hα : α = bootstrapBeta r m ∨ (1 ≤ ℓ ∧ α = bootstrapBeta r (ℓ + 1))) :
    let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
    μ.real ({ξ₀ : Set (ℤ × ℤ) |
        ε * (p : ℝ) ^ (-α) ≤ (bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m : ℝ)} ∩
      {ξ₀ : Set (ℤ × ℤ) | IsGoodBpHistory r ρ n D ℓ p δ (bpCompHistory r ρ n ξ₀ ℓ)}) ≤
      bpStepConst r ρ D * δ / ε := by
  classical
  intro μ
  let E := {ξ₀ : Set (ℤ × ℤ) |
    ε * (p : ℝ) ^ (-α) ≤ (bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m : ℝ)}
  let G := {ξ₀ : Set (ℤ × ℤ) | IsGoodBpHistory r ρ n D ℓ p δ (bpCompHistory r ρ n ξ₀ ℓ)}
  let HistAll : Finset (Fin (ℓ + 1) → Finset ℤ × Finset ℤ) :=
    Fintype.piFinset fun _ : Fin (ℓ + 1) ↦
      (Finset.Ico (0 : ℤ) n).powerset ×ˢ (Finset.Ico (0 : ℤ) n).powerset
  let GoodHist := HistAll.filter (IsGoodBpHistory r ρ n D ℓ p δ)
  let Fh : (Fin (ℓ + 1) → Finset ℤ × Finset ℤ) → Set (Set (ℤ × ℤ)) :=
    fun h ↦ {ξ₀ : Set (ℤ × ℤ) | bpCompHistory r ρ n ξ₀ ℓ = h}
  have hmE : MeasurableSet E := measurableSet_bpCompDeltaClumpCountD_ge r ρ n D (ℓ + 1) m _
  have hmF : ∀ h, MeasurableSet (Fh h) := fun h ↦ measurableSet_bpCompHistory_eq r ρ n ℓ h
  have hsub_G : E ∩ G ⊆ ⋃ h ∈ GoodHist, (E ∩ Fh h) := by
    intro ξ₀ ⟨hE, hG⟩
    rw [Set.mem_iUnion₂]
    refine ⟨bpCompHistory r ρ n ξ₀ ℓ, Finset.mem_filter.mpr ⟨?_, hG⟩, hE, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset, bpCompHistory_apply]
    exact bpCompState_subset_Ico r ρ n ξ₀ i.1
  have hdisj_F : (GoodHist : Set _).PairwiseDisjoint Fh := fun h₁ _ h₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ξ₀ h1 h2
    exact hne (h1.symm.trans h2)
  let M : ℝ := (2 * (D + ρ) + 1 : ℝ) ^ (bootstrapMHat r + 1)
  let validTypes : Finset (BpConfigType (bootstrapMHat r)) :=
    Finset.univ.filter (bpValidType r ℓ m)
  have hper_h : ∀ h ∈ GoodHist,
      ε * (p : ℝ) ^ (-α) * μ.real (E ∩ Fh h) ≤
        bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h) := fun h hh ↦ by
    have hgood : IsGoodBpHistory r ρ n D ℓ p δ h := (Finset.mem_filter.mp hh).2
    let Sfn : Set (ℤ × ℤ) → ℝ := fun ξ₀ ↦
      M * ∑ dir : Bool, ∑ τ ∈ validTypes, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀
    have hSfn_int : Integrable Sfn μ :=
      (integrable_finsetSum _ fun dir _ ↦ integrable_finsetSum _ fun τ _ ↦
        integrable_indicator_bpTypeCount r ρ n D ℓ dir h τ p).const_mul M
    have hpt_le : (E ∩ Fh h).indicator (fun _ ↦ ε * (p : ℝ) ^ (-α)) ≤ Sfn := fun ξ₀ ↦ by
      by_cases hmem : ξ₀ ∈ E ∩ Fh h
      · rw [Set.indicator_of_mem hmem]
        have hhist : bpCompHistory r ρ n ξ₀ ℓ = h := hmem.2
        have hgood_ξ : IsGoodBpHistory r ρ n D ℓ p δ (bpCompHistory r ρ n ξ₀ ℓ) := hhist ▸ hgood
        have hgood_d := (isGoodBpHistory_def r ρ n D ℓ p δ (bpCompHistory r ρ n ξ₀ ℓ)).mp hgood_ξ
        have hst_last : bpCompHistory r ρ n ξ₀ ℓ (Fin.last ℓ) = bpCompState r ρ n ξ₀ ℓ := by
          rw [bpCompHistory_apply]; rfl
        rw [hst_last] at hgood_d
        have hno_dir : ∀ dir : Bool,
            #(periodicClumpsIn n (bpRowDiam D ρ) (bootstrapMHat r + 1)
              (bpMainLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0 ∧
            #(periodicClumpsIn n (bpColDiam r ρ) (bootstrapMHat r + 1)
              (bpPerpLines dir (bpCompState r ρ n ξ₀ ℓ))) = 0 := fun dir ↦ by
          cases dir
          · simp only [bpMainLines_def, bpPerpLines_def]; exact ⟨hgood_d.1.2, hgood_d.2.1.1⟩
          · simp only [bpMainLines_def, bpPerpLines_def]; exact ⟨hgood_d.1.1, hgood_d.2.1.2⟩
        have hdom_t := card_new_clumps_dir_le_sum_bpTypeCount hn hm_le true
          (hno_dir true).1 (hno_dir true).2
        have hdom_f := card_new_clumps_dir_le_sum_bpTypeCount hn hm_le false
          (hno_dir false).1 (hno_dir false).2
        have hdelta_eq : (bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m : ℝ) =
            (#(periodicClumpsIn n D m (bpMainLines true (bpCompState r ρ n ξ₀ (ℓ + 1))) \
                periodicClumpsIn n D m (bpMainLines true (bpCompState r ρ n ξ₀ ℓ))) : ℝ) +
            (#(periodicClumpsIn n D m (bpMainLines false (bpCompState r ρ n ξ₀ (ℓ + 1))) \
                periodicClumpsIn n D m (bpMainLines false (bpCompState r ρ n ξ₀ ℓ))) : ℝ) := by
          rw [bpCompDeltaClumpCountD_succ_eq_sdiff hm1]
          simp [bpMainLines_def]
        have hE_le : ε * (p : ℝ) ^ (-α) ≤ (bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m : ℝ) :=
          hmem.1
        have hSfn_eq : Sfn ξ₀ = M * ((∑ τ ∈ validTypes, bpTypeCount r ρ n D ℓ true h τ ξ₀) +
            (∑ τ ∈ validTypes, bpTypeCount r ρ n D ℓ false h τ ξ₀)) := by
          dsimp only [Sfn]
          rw [Fintype.sum_bool]
          congr 1; congr 1 <;> refine Finset.sum_congr rfl fun τ _ ↦ Set.indicator_of_mem hmem.2 _
        rw [hhist] at hdom_t hdom_f
        rw [hSfn_eq, mul_add]
        linarith
      · rw [Set.indicator_of_notMem hmem]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun dir _ ↦ Finset.sum_nonneg fun τ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ bpTypeCount_nonneg ..) _)
    have hint_lhs : ∫ ξ₀, (E ∩ Fh h).indicator (fun _ ↦ ε * (p : ℝ) ^ (-α)) ξ₀ ∂μ =
        ε * (p : ℝ) ^ (-α) * μ.real (E ∩ Fh h) := by
      rw [integral_indicator_const _ (hmE.inter (hmF h)), smul_eq_mul, mul_comm]
    have hint_rhs : ∫ ξ₀, Sfn ξ₀ ∂μ ≤
        bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h) := by
      dsimp only [Sfn]
      rw [integral_const_mul,
        integral_finsetSum _ fun dir _ ↦ integrable_finsetSum _ fun τ _ ↦
          integrable_indicator_bpTypeCount r ρ n D ℓ dir h τ p]
      have hsum_dir : ∑ dir : Bool, ∫ ξ₀,
          (∑ τ ∈ validTypes, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀) ∂μ ≤
          2 * ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
            (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) := by
        have hper_dir : ∀ dir : Bool, ∫ ξ₀,
            (∑ τ ∈ validTypes, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀) ∂μ ≤
            ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
              (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) := fun dir ↦ by
          rw [integral_finsetSum _ fun τ _ ↦
            integrable_indicator_bpTypeCount r ρ n D ℓ dir h τ p]
          have hcard_le : (#validTypes : ℝ) ≤
              (Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1 := by
            have h1 : #validTypes ≤ Fintype.card (BpConfigType (bootstrapMHat r)) :=
              Finset.card_le_univ validTypes
            have h1R : (#validTypes : ℝ) ≤ (Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) := by
              exact_mod_cast h1
            linarith
          have hnn : 0 ≤ bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h) :=
            mul_nonneg (mul_nonneg (mul_nonneg (bpPerTypeConst_pos r ρ D).le hδ0.le)
              (Real.rpow_pos_of_pos hp (-α)).le) measureReal_nonneg
          calc
            ∑ τ ∈ validTypes, ∫ ξ₀, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀ ∂μ
              ≤ ∑ _τ ∈ validTypes,
                  (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) :=
                Finset.sum_le_sum fun τ hτ ↦
                  integral_bpTypeCount_good_le hr hn hℓ dir hp hδ0 hδ1 hgood
                    (Finset.mem_filter.mp hτ).2 hα
            _ = (#validTypes : ℝ) *
                  (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) := by
                simp [nsmul_eq_mul]
            _ ≤ ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
                  (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) :=
                mul_le_mul_of_nonneg_right hcard_le hnn
        calc
          ∑ dir : Bool, ∫ ξ₀,
              (∑ τ ∈ validTypes, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀) ∂μ
            ≤ ∑ _dir : Bool, (((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
                (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h))) :=
              Finset.sum_le_sum fun dir _ ↦ hper_dir dir
          _ = 2 * ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
                (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) := by
              simp; ring
      calc
        M * ∑ dir : Bool, ∫ ξ₀,
            (∑ τ ∈ validTypes, (Fh h).indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀) ∂μ
          ≤ M * (2 * ((Fintype.card (BpConfigType (bootstrapMHat r)) : ℝ) + 1) *
              (bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h))) :=
            mul_le_mul_of_nonneg_left hsum_dir (by positivity)
        _ = bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h) := by
            dsimp only [bpStepConst, M]; ring
    have hmono := integral_mono ((integrable_const _).indicator (hmE.inter (hmF h))) hSfn_int hpt_le
    rw [hint_lhs] at hmono
    exact hmono.trans hint_rhs
  have hsum_F_le : ∑ h ∈ GoodHist, μ.real (Fh h) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj_F (fun h _ ↦ hmF h)]
    exact measureReal_le_one
  have hpos_scale : 0 < ε * (p : ℝ) ^ (-α) := mul_pos hε (Real.rpow_pos_of_pos hp (-α))
  have hmul_le : ε * (p : ℝ) ^ (-α) * μ.real (E ∩ G) ≤
      bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) := by
    calc
      ε * (p : ℝ) ^ (-α) * μ.real (E ∩ G)
        ≤ ε * (p : ℝ) ^ (-α) * μ.real (⋃ h ∈ GoodHist, (E ∩ Fh h)) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_G)) hpos_scale.le
      _ ≤ ε * (p : ℝ) ^ (-α) * ∑ h ∈ GoodHist, μ.real (E ∩ Fh h) :=
          mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le GoodHist _) hpos_scale.le
      _ = ∑ h ∈ GoodHist, (ε * (p : ℝ) ^ (-α) * μ.real (E ∩ Fh h)) := Finset.mul_sum ..
      _ ≤ ∑ h ∈ GoodHist, (bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real (Fh h)) :=
          Finset.sum_le_sum hper_h
      _ = bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * ∑ h ∈ GoodHist, μ.real (Fh h) :=
          (Finset.mul_sum ..).symm
      _ ≤ bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) * 1 :=
          mul_le_mul_of_nonneg_left hsum_F_le
            (mul_nonneg (mul_nonneg (bpStepConst_pos r ρ D).le hδ0.le)
              (Real.rpow_pos_of_pos hp (-α)).le)
      _ = bpStepConst r ρ D * δ * (p : ℝ) ^ (-α) := mul_one _
  rw [le_div_iff₀ hε]
  have hp_pos := Real.rpow_pos_of_pos hp (-α)
  exact le_of_mul_le_mul_right (by linarith) hp_pos

end OneStepMarkov

/-! ### 2. Clump-count induction -/

section ClumpInduction

private lemma powerUpper_add_natCast {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X Y : ∀ p, Ω p → ℕ} {α : ℝ}
    (hX : PowerUpper μ (fun p ω ↦ (X p ω : ℝ≥0∞)) α)
    (hY : PowerUpper μ (fun p ω ↦ (Y p ω : ℝ≥0∞)) α) :
    PowerUpper μ (fun p ω ↦ ((X p ω + Y p ω : ℕ) : ℝ≥0∞)) α := by
  rw [powerUpper_def] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun p : unitInterval ↦
      (μ p).real {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (X p ω : ℝ≥0∞)} +
      (μ p).real {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (Y p ω : ℝ≥0∞)})
      smallProbFilter (nhds 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  have hsub : {ω | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ ((X p ω + Y p ω : ℕ) : ℝ≥0∞)} ⊆
      {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (X p ω : ℝ≥0∞)} ∪
      {ω | ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) ≤ (Y p ω : ℝ≥0∞)} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hX_lt : (X p ω : ℝ) < (ε / 2) * (p : ℝ) ^ (-α) := by
      have h1 : (X p ω : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) := lt_of_not_ge hnot.1
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
      exact h1
    have hY_lt : (Y p ω : ℝ) < (ε / 2) * (p : ℝ) ^ (-α) := by
      have h2 : (Y p ω : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) * (p : ℝ) ^ (-α)) := lt_of_not_ge hnot.2
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
      exact h2
    have hXY_ge : ε * (p : ℝ) ^ (-α) ≤ ((X p ω + Y p ω : ℕ) : ℝ) := by
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hω
      exact hω
    push_cast at hXY_ge; linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (measureReal_union_le _ _)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → unitInterval → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) smallProbFilter (nhds 0)) :
    Tendsto (fun p ↦ ∑ i ∈ s, f i p) smallProbFilter (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_prob_not_isGoodBpHistory_zero {r ρ ℓ D : ℕ} {n : unitInterval → ℕ}
    (hn_o : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-bootstrapGamma r))
    (ihL : ∀ D' m, 1 ≤ m → m ≤ bootstrapMHat r + 1 →
      PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (bpCompClumpCountD r ρ (n p) D' ξ₀ ℓ m : ℝ≥0∞)) (bootstrapBeta r m))
    (ihD : ∀ (_ : 1 ≤ ℓ) D' m, 1 ≤ m → m ≤ bootstrapMHat r + 1 →
      PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (bpCompDeltaClumpCountD r ρ (n p) D' ξ₀ ℓ m : ℝ≥0∞))
        (bootstrapBeta r (max m ℓ)))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p : unitInterval ↦
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | IsGoodBpHistory r ρ (n p) D ℓ p δ (bpCompHistory r ρ (n p) ξ₀ ℓ)}ᶜ)
      smallProbFilter (nhds 0) := by
  let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
  let Dr := bpRowDiam D ρ
  let Dc := bpColDiam r ρ
  let mhat := bootstrapMHat r
  let B_row0 : unitInterval → Set (Set (ℤ × ℤ)) :=
    fun p ↦ {ξ₀ | bpCompClumpCountD r ρ (n p) Dr ξ₀ ℓ (mhat + 1) ≠ 0}
  let B_col0 : unitInterval → Set (Set (ℤ × ℤ)) :=
    fun p ↦ {ξ₀ | bpCompClumpCountD r ρ (n p) Dc ξ₀ ℓ (mhat + 1) ≠ 0}
  let B_L : ℕ → ℕ → unitInterval → Set (Set (ℤ × ℤ)) := fun D' j p ↦
    {ξ₀ | ENNReal.ofReal (δ * (p : ℝ) ^ (-bootstrapBeta r j)) ≤
      (bpCompClumpCountD r ρ (n p) D' ξ₀ ℓ j : ℝ≥0∞)}
  let B_D : ℕ → ℕ → unitInterval → Set (Set (ℤ × ℤ)) := fun D' j p ↦
    {ξ₀ | ENNReal.ofReal (δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ))) ≤
      (bpCompDeltaClumpCountD r ρ (n p) D' ξ₀ ℓ j : ℝ≥0∞)}
  have hB_row0 : Tendsto (fun p ↦ (μ p).real (B_row0 p)) smallProbFilter (nhds 0) := by
    have hpu := ihL Dr (mhat + 1) (by omega) le_rfl
    rw [bootstrapBeta_succ_bootstrapMHat] at hpu
    exact (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu
  have hB_col0 : Tendsto (fun p ↦ (μ p).real (B_col0 p)) smallProbFilter (nhds 0) := by
    have hpu := ihL Dc (mhat + 1) (by omega) le_rfl
    rw [bootstrapBeta_succ_bootstrapMHat] at hpu
    exact (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu
  have hB_L : ∀ D', ∀ j ∈ Finset.Icc 1 mhat,
      Tendsto (fun p ↦ (μ p).real (B_L D' j p)) smallProbFilter (nhds 0) := fun D' j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact (powerUpper_def ..).mp (ihL D' j hj.1 (by omega)) δ hδ
  have hB_D : 1 ≤ ℓ → ∀ D', ∀ j ∈ Finset.Icc 1 mhat,
      Tendsto (fun p ↦ (μ p).real (B_D D' j p)) smallProbFilter (nhds 0) := fun hℓ1 D' j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact (powerUpper_def ..).mp (ihD hℓ1 D' j hj.1 (by omega)) δ hδ
  let upper : unitInterval → ℝ := fun p ↦
    (μ p).real (B_row0 p) + (μ p).real (B_col0 p) +
    (∑ j ∈ Finset.Icc 1 mhat, ((μ p).real (B_L Dr j p) + (μ p).real (B_L Dc j p))) +
    if 1 ≤ ℓ then
      ∑ j ∈ Finset.Icc 1 mhat, ((μ p).real (B_D Dr j p) + (μ p).real (B_D Dc j p))
    else 0
  have hupper_zero : Tendsto upper smallProbFilter (nhds 0) := by
    have hsumL : Tendsto (fun p ↦ ∑ j ∈ Finset.Icc 1 mhat,
        ((μ p).real (B_L Dr j p) + (μ p).real (B_L Dc j p))) smallProbFilter (nhds 0) :=
      tendsto_finset_sum_zero (Finset.Icc 1 mhat) fun j hj ↦ by
        simpa using (hB_L Dr j hj).add (hB_L Dc j hj)
    have hsumD : Tendsto (fun p ↦ if 1 ≤ ℓ then
        ∑ j ∈ Finset.Icc 1 mhat, ((μ p).real (B_D Dr j p) + (μ p).real (B_D Dc j p))
        else 0) smallProbFilter (nhds 0) := by
      split_ifs with hℓ1
      · exact tendsto_finset_sum_zero (Finset.Icc 1 mhat) fun j hj ↦ by
          simpa using (hB_D hℓ1 Dr j hj).add (hB_D hℓ1 Dc j hj)
      · exact tendsto_const_nhds
    simpa [upper] using ((hB_row0.add hB_col0).add hsumL).add hsumD
  have hn_bound : ∀ᶠ p : unitInterval in smallProbFilter,
      (n p : ℝ) ≤ δ * (p : ℝ) ^ (-bootstrapGamma r) := by
    filter_upwards [eventually_pos_smallProbFilter, hn_o.bound hδ] with p hp hb
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg (n p)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, hn_bound] with p hp hnp
  let badUnion : Set (Set (ℤ × ℤ)) :=
    (B_row0 p ∪ B_col0 p) ∪
    (⋃ j ∈ Finset.Icc 1 mhat, (B_L Dr j p ∪ B_L Dc j p)) ∪
    (if 1 ≤ ℓ then ⋃ j ∈ Finset.Icc 1 mhat, (B_D Dr j p ∪ B_D Dc j p) else ∅)
  have hsub_bad :
      {ξ₀ | IsGoodBpHistory r ρ (n p) D ℓ p δ (bpCompHistory r ρ (n p) ξ₀ ℓ)}ᶜ ⊆ badUnion := by
    intro ξ₀ hnot
    by_contra hnot_bad
    apply hnot
    rw [Set.mem_ofPred_eq, isGoodBpHistory_def]
    have hst_eq : bpCompHistory r ρ (n p) ξ₀ ℓ (Fin.last ℓ) = bpCompState r ρ (n p) ξ₀ ℓ := by
      rw [bpCompHistory_apply]; rfl
    rw [hst_eq]
    have hnot_row0 : ξ₀ ∉ B_row0 p := fun h ↦ hnot_bad (Or.inl (Or.inl (Or.inl h)))
    have hnot_col0 : ξ₀ ∉ B_col0 p := fun h ↦ hnot_bad (Or.inl (Or.inl (Or.inr h)))
    have hrow0_eq : bpCompClumpCountD r ρ (n p) Dr ξ₀ ℓ (mhat + 1) = 0 := not_ne_iff.mp hnot_row0
    have hcol0_eq : bpCompClumpCountD r ρ (n p) Dc ξ₀ ℓ (mhat + 1) = 0 := not_ne_iff.mp hnot_col0
    rw [bpCompClumpCountD_pos_m (by omega)] at hrow0_eq hcol0_eq
    dsimp only [mhat, Dr, Dc] at hrow0_eq hcol0_eq
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hnp, fun j hj1 hjm ↦ ?_,
      fun hℓ1 j hj1 hjm ↦ ?_⟩
    · have hj_mem : j ∈ Finset.Icc 1 mhat := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
      have h1 : ξ₀ ∉ B_L Dr j p := fun h ↦
        hnot_bad (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_mem, Or.inl h⟩)))
      have h2 : ξ₀ ∉ B_L Dc j p := fun h ↦
        hnot_bad (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_mem, Or.inr h⟩)))
      have hle_of_not : ∀ D', ξ₀ ∉ B_L D' j p →
          ((#(periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ ℓ).1) +
            #(periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ ℓ).2) : ℕ) : ℝ) ≤
            δ * (p : ℝ) ^ (-bootstrapBeta r j) := fun D' hnB ↦ by
        have hlt : (bpCompClumpCountD r ρ (n p) D' ξ₀ ℓ j : ℝ≥0∞) <
            ENNReal.ofReal (δ * (p : ℝ) ^ (-bootstrapBeta r j)) := lt_of_not_ge hnB
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (Real.rpow_pos_of_pos hp _))] at hlt
        rw [bpCompClumpCountD_pos_m hj1] at hlt
        exact hlt.le
      exact ⟨hle_of_not Dr h1, hle_of_not Dc h2⟩
    · have hj_mem : j ∈ Finset.Icc 1 mhat := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
      have h1 : ξ₀ ∉ B_D Dr j p := fun h ↦ hnot_bad (Or.inr (by
        simp only [hℓ1, ↓reduceIte]; exact Set.mem_iUnion₂.mpr ⟨j, hj_mem, Or.inl h⟩))
      have h2 : ξ₀ ∉ B_D Dc j p := fun h ↦ hnot_bad (Or.inr (by
        simp only [hℓ1, ↓reduceIte]; exact Set.mem_iUnion₂.mpr ⟨j, hj_mem, Or.inr h⟩))
      have hstp_eq : bpCompHistory r ρ (n p) ξ₀ ℓ ⟨ℓ - 1, by omega⟩ =
          bpCompState r ρ (n p) ξ₀ (ℓ - 1) := by rw [bpCompHistory_apply]
      have hℓ_succ : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ1
      have hle_of_not : ∀ D', ξ₀ ∉ B_D D' j p →
          ((#(periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ ℓ).1 \
              periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ (ℓ - 1)).1) +
            #(periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ ℓ).2 \
              periodicClumpsIn (n p) D' j (bpCompState r ρ (n p) ξ₀ (ℓ - 1)).2) : ℕ) : ℝ) ≤
            δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ)) := fun D' hnB ↦ by
        have hlt : (bpCompDeltaClumpCountD r ρ (n p) D' ξ₀ ℓ j : ℝ≥0∞) <
            ENNReal.ofReal (δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ))) := lt_of_not_ge hnB
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (Real.rpow_pos_of_pos hp _))] at hlt
        have hsd := bpCompDeltaClumpCountD_succ_eq_sdiff (r := r) (ρ := ρ) (n := n p) (D := D')
          hj1 ξ₀ (ℓ - 1)
        rw [hℓ_succ] at hsd
        rw [hsd] at hlt
        exact hlt.le
      rw [hstp_eq]
      exact ⟨hle_of_not Dr h1, hle_of_not Dc h2⟩
  have hub1 : (μ p).real (B_row0 p ∪ B_col0 p) ≤ (μ p).real (B_row0 p) + (μ p).real (B_col0 p) :=
    measureReal_union_le _ _
  have hub2 : (μ p).real (⋃ j ∈ Finset.Icc 1 mhat, (B_L Dr j p ∪ B_L Dc j p)) ≤
      ∑ j ∈ Finset.Icc 1 mhat, ((μ p).real (B_L Dr j p) + (μ p).real (B_L Dc j p)) :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _)
  have hub3 : (μ p).real (if 1 ≤ ℓ then ⋃ j ∈ Finset.Icc 1 mhat, (B_D Dr j p ∪ B_D Dc j p) else ∅) ≤
      if 1 ≤ ℓ then
        ∑ j ∈ Finset.Icc 1 mhat, ((μ p).real (B_D Dr j p) + (μ p).real (B_D Dc j p))
      else 0 := by
    split_ifs with hℓ1
    · exact (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _)
    · simp
  calc
    (μ p).real {ξ₀ | IsGoodBpHistory r ρ (n p) D ℓ p δ (bpCompHistory r ρ (n p) ξ₀ ℓ)}ᶜ
      ≤ (μ p).real badUnion := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_bad)
    _ ≤ (μ p).real ((B_row0 p ∪ B_col0 p) ∪ (⋃ j ∈ Finset.Icc 1 mhat, (B_L Dr j p ∪ B_L Dc j p))) +
          (μ p).real (if 1 ≤ ℓ then ⋃ j ∈ Finset.Icc 1 mhat, (B_D Dr j p ∪ B_D Dc j p) else ∅) :=
        measureReal_union_le _ _
    _ ≤ (μ p).real (B_row0 p ∪ B_col0 p) +
          (μ p).real (⋃ j ∈ Finset.Icc 1 mhat, (B_L Dr j p ∪ B_L Dc j p)) +
          (μ p).real (if 1 ≤ ℓ then ⋃ j ∈ Finset.Icc 1 mhat, (B_D Dr j p ∪ B_D Dc j p) else ∅) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ upper p := add_le_add (add_le_add hub1 hub2) hub3

/-- **General-diameter clump induction**: assuming $r \ge 2$,
$1 \le n(p)$ eventually, and $n(p) \ll p^{-\gamma}$, for every round $0 \le \ell \le \hat{m} + 1$,
every clump diameter $D \in \mathbb{N}$, and every $1 \le m \le \hat{m} + 1$, we have
$L_m^{(\ell)}(D) \le_{\mathrm{p}} \beta(m)$ and (for $\ell \ge 1$)
$\Delta L_m^{(\ell)}(D) \le_{\mathrm{p}} \beta(\max(m, \ell))$. -/
theorem lemma_bp_lb_key_generalD {r ρ : ℕ} (hr : 2 ≤ r) {n : unitInterval → ℕ}
    (hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hn_o : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) :
    ∀ ℓ ≤ bootstrapMHat r + 1,
      (∀ D m, 1 ≤ m → m ≤ bootstrapMHat r + 1 →
        PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (bpCompClumpCountD r ρ (n p) D ξ₀ ℓ m : ℝ≥0∞))
          (bootstrapBeta r m)) ∧
      (∀ (_ : 1 ≤ ℓ) D m, 1 ≤ m → m ≤ bootstrapMHat r + 1 →
        PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (bpCompDeltaClumpCountD r ρ (n p) D ξ₀ ℓ m : ℝ≥0∞))
          (bootstrapBeta r (max m ℓ))) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _
    refine ⟨fun D m hm1 _ ↦ ?_, fun h0 ↦ (by omega : False).elim⟩
    rw [powerUpper_def]; intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have hemp : {ξ₀ : Set (ℤ × ℤ) |
        ENNReal.ofReal (ε * (p : ℝ) ^ (-bootstrapBeta r m)) ≤
          (bpCompClumpCountD r ρ (n p) D ξ₀ 0 m : ℝ≥0∞)} = ∅ := by
      ext ξ₀
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : bpCompClumpCountD r ρ (n p) D ξ₀ 0 m = 0 := by
        rw [bpCompClumpCountD_pos_m hm1, bpCompState_zero]
        have hemp' : periodicClumpsIn (n p) D m ∅ = ∅ := by
          ext S
          simp only [mem_periodicClumpsIn, Finset.subset_empty, Finset.notMem_empty, iff_false,
            not_and]
          intro hS_emp hcl
          have hcard := ((isPeriodicClump_def _ _ _ _).mp hcl).2.1
          rw [hS_emp, Finset.card_empty] at hcard
          omega
        simp [hemp']
      rw [h0, Nat.cast_zero]
      exact not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hε (Real.rpow_pos_of_pos hp _)))
    rw [hemp, measureReal_empty]
  | succ ℓ ih =>
    intro hℓ_succ
    have hℓ : ℓ ≤ bootstrapMHat r := by omega
    obtain ⟨ihL, ihD⟩ := ih (by omega)
    have hdelta : ∀ D m, 1 ≤ m → m ≤ bootstrapMHat r + 1 →
        PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (bpCompDeltaClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m : ℝ≥0∞))
          (bootstrapBeta r (max m (ℓ + 1))) := by
      intro D m hm1 hm_le
      rw [powerUpper_def]; intro ε hε
      let α : ℝ := bootstrapBeta r (max m (ℓ + 1))
      have hα : α = bootstrapBeta r m ∨ (1 ≤ ℓ ∧ α = bootstrapBeta r (ℓ + 1)) := by
        by_cases hℓ0 : ℓ = 0
        · left; dsimp only [α]; rw [hℓ0]; congr 1; omega
        · rcases le_or_gt (ℓ + 1) m with hge | hlt
          · left; dsimp only [α]; rw [max_eq_left hge]
          · right; exact ⟨by omega, by dsimp only [α]; rw [max_eq_right hlt.le]⟩
      rw [Metric.tendsto_nhds]; intro η hη
      let C := bpStepConst r ρ D
      have hC_pos : 0 < C := bpStepConst_pos r ρ D
      let δ : ℝ := min 1 (ε * η / (2 * C))
      have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hCδ_le : C * δ / ε ≤ η / 2 := by
        have hδ_le : δ ≤ ε * η / (2 * C) := min_le_right _ _
        have h1 : C * δ ≤ ε * η / 2 := by
          calc
            C * δ ≤ C * (ε * η / (2 * C)) := mul_le_mul_of_nonneg_left hδ_le hC_pos.le
            _ = ε * η / 2 := by field_simp
        rw [div_le_iff₀ hε]; linarith
      have hgood_tend := tendsto_prob_not_isGoodBpHistory_zero (D := D) hn_o ihL ihD hδ0
      have hbad_lt := hgood_tend.eventually (gt_mem_nhds (half_pos hη))
      filter_upwards [eventually_pos_smallProbFilter, hn1, hbad_lt] with p hp hpn hbad
      rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
      let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
      let E := {ξ₀ : Set (ℤ × ℤ) |
        ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤
          (bpCompDeltaClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m : ℝ≥0∞)}
      let E' := {ξ₀ : Set (ℤ × ℤ) |
        ε * (p : ℝ) ^ (-α) ≤ (bpCompDeltaClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m : ℝ)}
      let G := {ξ₀ : Set (ℤ × ℤ) |
        IsGoodBpHistory r ρ (n p) D ℓ p δ (bpCompHistory r ρ (n p) ξ₀ ℓ)}
      have hEE' : E = E' := by
        ext ξ₀
        simp only [E, E', Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
      have hsub : E ⊆ (E' ∩ G) ∪ Gᶜ := fun ξ₀ hξ ↦ by
        rw [hEE'] at hξ
        by_cases hG : ξ₀ ∈ G
        · exact Or.inl ⟨hξ, hG⟩
        · exact Or.inr hG
      have hgood_le := bpCompDeltaClumpCountD_prob_good_le (ρ := ρ) (D := D) hr hpn hm1 hm_le hℓ hp
        hδ0 hδ1 hε hα
      calc
        μ.real E ≤ μ.real ((E' ∩ G) ∪ Gᶜ) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ μ.real (E' ∩ G) + μ.real Gᶜ := measureReal_union_le _ _
        _ ≤ C * δ / ε + μ.real Gᶜ := add_le_add hgood_le le_rfl
        _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt hCδ_le hbad
        _ = η := add_halves η
    refine ⟨fun D m hm1 hm_le ↦ ?_, fun _ D m hm1 hm_le ↦ hdelta D m hm1 hm_le⟩
    have hdelta_m : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (bpCompDeltaClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m : ℝ≥0∞))
        (bootstrapBeta r m) := by
      have hanti : bootstrapBeta r (max m (ℓ + 1)) ≤ bootstrapBeta r m :=
        bootstrapBeta_antiOn (by omega) (Set.mem_Iic.mpr hm_le)
          (Set.mem_Iic.mpr (max_le hm_le hℓ_succ)) (le_max_left m (ℓ + 1))
      exact (hdelta D m hm1 hm_le).mono_exponent hanti
    have hsum_pu := powerUpper_add_natCast (ihL D m hm1 hm_le) hdelta_m
    refine hsum_pu.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
    have hmono : bpCompClumpCountD r ρ (n p) D ξ₀ ℓ m ≤
        bpCompClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m :=
      bpCompClumpCountD_mono_round r ρ (n p) D ξ₀ m (Nat.le_succ ℓ)
    have hadd : bpCompClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m =
        bpCompClumpCountD r ρ (n p) D ξ₀ ℓ m + bpCompDeltaClumpCountD r ρ (n p) D ξ₀ (ℓ + 1) m := by
      rw [bpCompDeltaClumpCountD_def, Nat.add_sub_cancel]
      omega
    rw [hadd]

/-- **`\label{lemma-bp-lb-key}`**: Assuming $r \ge 2$, $1 \le n(p)$ eventually, and
$n(p) \ll p^{-\gamma}$, for every $1 \le \ell \le \hat{m} + 1$ and $0 \le m \le \hat{m} + 1$,
$L_m^{(\ell)} \le_{\mathrm{p}} \beta(m)$, and for every $1 \le \ell \le \hat{m} + 1$ and
$1 \le m \le \ell$, $\Delta L_m^{(\ell)} \le_{\mathrm{p}} \beta(\ell)$. -/
theorem lemma_bp_lb_key {r ρ : ℕ} (hr : 2 ≤ r) {n : unitInterval → ℕ}
    (hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hn_o : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ bootstrapMHat r + 1 → ∀ m ≤ bootstrapMHat r + 1,
      PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (bpCompClumpCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
        (bootstrapBeta r m)) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ bootstrapMHat r + 1 → ∀ m, 1 ≤ m → m ≤ ℓ →
      PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (bpCompDeltaClumpCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
        (bootstrapBeta r ℓ)) := by
  have hgen := lemma_bp_lb_key_generalD (ρ := ρ) hr hn1 hn_o
  refine ⟨fun ℓ _ hℓ_le m hm_le ↦ ?_, fun ℓ hℓ1 hℓ_le m hm1 hmℓ ↦ ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [powerUpper_def]; intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_pos_smallProbFilter, hn_o.bound (half_pos hε)] with p hp hb
      rw [Real.norm_of_nonneg (Nat.cast_nonneg (n p)),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb
      have hemp : {ξ₀ : Set (ℤ × ℤ) |
          ENNReal.ofReal (ε * (p : ℝ) ^ (-bootstrapBeta r 0)) ≤
            (bpCompClumpCount r ρ (n p) ξ₀ ℓ 0 : ℝ≥0∞)} = ∅ := by
        ext ξ₀
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          bpCompClumpCount_def, bpCompClumpCountD_zero_m, bootstrapBeta_zero,
          ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
        have hp_pos := Real.rpow_pos_of_pos hp (-bootstrapGamma r)
        nlinarith
      rw [hemp, measureReal_empty]
    · simpa [bpCompClumpCount_def] using
        (hgen ℓ hℓ_le).1 (3 * ρ) m (Nat.one_le_iff_ne_zero.mpr hm0) hm_le
  · have hmax : max m ℓ = ℓ := max_eq_right hmℓ
    simpa [bpCompDeltaClumpCount_def, hmax] using
      (hgen ℓ hℓ_le).2 hℓ1 (3 * ρ) m hm1 (hmℓ.trans hℓ_le)

end ClumpInduction

/-! ### 3. Bootstrap percolation lower bound -/

section BootstrapLowerMain

private lemma bootstrapBeta_one_le_gamma_sub_one {r : ℕ} (hr : 2 ≤ r) :
    bootstrapBeta r 1 ≤ bootstrapGamma r - 1 := by
  by_cases hm0 : bootstrapMHat r = 0
  · have h1 : bootstrapBeta r 1 = 0 := by
      simpa [hm0] using bootstrapBeta_succ_bootstrapMHat r
    linarith [one_le_bootstrapGamma hr]
  · have h1 : 1 ≤ bootstrapMHat r := Nat.one_le_iff_ne_zero.mpr hm0
    have hdec := (lemma_bp_lb_dec r).2 1 h1
    push_cast at hdec; linarith

private lemma eventually_one_le_of_rpow_isLittleO {r : ℕ} (hr : 2 ≤ r) {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(bootstrapGamma r - 1))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ)) :
    ∀ᶠ p in smallProbFilter, 1 ≤ n p := by
  filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound (by norm_num : (0 : ℝ) < 1 / 2)] with
    p hp hb
  have hge1 : 1 ≤ (p : ℝ) ^ (-(bootstrapGamma r - 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (unitInterval.le_one p)
      (by linarith [one_le_bootstrapGamma hr])
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg (n p))] at hb
  exact_mod_cast show (1 : ℝ) ≤ (n p : ℝ) by linarith

private lemma prob_initial_black_density_le {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {δ : ℝ}
    (hδ : 0 < δ) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ : Set (ℤ × ℤ) | δ * (n : ℝ) ^ 2 ≤
          ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard : ℝ)} ≤
      (p : ℝ) / δ := by
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let N₀ : Set (ℤ × ℤ) → ℝ := fun ξ₀ ↦ ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard : ℝ)
  have hN₀_eq : N₀ = fun ξ₀ ↦ ∑ x ∈ latticeBox2D n,
      ({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
    ext ξ₀
    classical
    have hfin : (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).Finite :=
      (latticeBox2D n).finite_toSet.subset Set.inter_subset_right
    have hcard : (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard =
        #((latticeBox2D n).filter fun x ↦ x ∈ ξ₀) := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, and_comm]
    dsimp only [N₀]
    rw [hcard, Finset.sum_indicator_eq_sum_filter]
    simp
  have hm_pt : ∀ x : ℤ × ℤ, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} := fun x ↦ by
    have heq : {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} =
        {ξ₀ : Set (ℤ × ℤ) | (({x} : Finset (ℤ × ℤ)) : Set _) ⊆ ξ₀} := by
      ext ξ₀; simp
    rw [heq]; exact measurableSet_subset_finset {x}
  have hint_pt : ∀ x : ℤ × ℤ,
      Integrable (({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ)) μ := fun x ↦
    (integrable_const (1 : ℝ)).indicator (hm_pt x)
  have hN₀_int : Integrable N₀ μ := by
    rw [hN₀_eq]; exact integrable_finsetSum _ fun x _ ↦ hint_pt x
  have hN₀_meas : Measurable N₀ := by
    rw [hN₀_eq]; exact Finset.measurable_sum _ fun x _ ↦ measurable_one.indicator (hm_pt x)
  have hint_val : ∫ ξ₀, N₀ ξ₀ ∂μ = (n : ℝ) ^ 2 * (p : ℝ) := by
    rw [hN₀_eq, integral_finsetSum _ fun x _ ↦ hint_pt x]
    have hterm : ∀ x ∈ latticeBox2D n,
        ∫ ξ₀, ({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ∂μ = (p : ℝ) := by
      intro x _
      rw [integral_indicator_one (hm_pt x)]
      have heq : {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} =
          {ξ₀ : Set (ℤ × ℤ) | (({x} : Finset (ℤ × ℤ)) : Set _) ⊆ ξ₀} := by ext ξ₀; simp
      rw [heq, setBernoulli_real_subset_finset p (Set.subset_univ _)]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_latticeBox2D, nsmul_eq_mul]
    push_cast; rfl
  let E := {ξ₀ : Set (ℤ × ℤ) | δ * (n : ℝ) ^ 2 ≤ N₀ ξ₀}
  have hmE : MeasurableSet E := measurableSet_le measurable_const hN₀_meas
  have hle_pt : E.indicator (fun _ ↦ δ * (n : ℝ) ^ 2) ≤ N₀ := fun ξ₀ ↦ by
    by_cases hξ : ξ₀ ∈ E
    · rw [Set.indicator_of_mem hξ]; exact hξ
    · rw [Set.indicator_of_notMem hξ]; exact Nat.cast_nonneg _
  have hmarkov : δ * (n : ℝ) ^ 2 * μ.real E ≤ (n : ℝ) ^ 2 * (p : ℝ) := by
    have h1 := integral_mono ((integrable_const _).indicator hmE) hN₀_int hle_pt
    rw [integral_indicator_const _ hmE, smul_eq_mul, mul_comm, hint_val] at h1
    exact h1
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ hδ]
  exact le_of_mul_le_mul_right (by linarith) hn2_pos

/-- **Periodic-boundary density decay for bootstrap percolation**: for $r \ge 2$ and
$p^{-(\gamma - 1)} \ll n(p) \ll p^{-\gamma}$, the final periodic-boundary occupied density
$|\xi_\infty| / n(p)^2$ converges to $0$ in probability. -/
theorem periodic_density_tendsto_zero_bootstrapZeroSet {r ρ : ℕ} (hr : 2 ≤ r)
    {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(bootstrapGamma r - 1))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) :
    ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  intro ε hε
  let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
  let mhat := bootstrapMHat r
  have hn1 := eventually_one_le_of_rpow_isLittleO hr hn_lb
  have hkey := lemma_bp_lb_key_generalD (ρ := ρ) hr hn1 hn_ub
  let E₁ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | bpCompDeltaClumpCountD r ρ (n p) (3 * ρ) ξ₀ (mhat + 1) 1 ≠ 0}
  let E₂ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | (ε / 2) * (n p : ℝ) ≤ (bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 : ℝ)}
  let E₃ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | (ε / 2) * (n p : ℝ) ^ 2 ≤ ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ)}
  have hE₁ : Tendsto (fun p ↦ (μ p).real (E₁ p)) smallProbFilter (nhds 0) := by
    have hpu := (hkey (mhat + 1) le_rfl).2 (by omega) (3 * ρ) 1 le_rfl (by omega)
    have hmax : max 1 (mhat + 1) = mhat + 1 := by omega
    rw [hmax, bootstrapBeta_succ_bootstrapMHat] at hpu
    exact (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu
  have hE₂ : Tendsto (fun p ↦ (μ p).real (E₂ p)) smallProbFilter (nhds 0) := by
    have hpu := ((hkey mhat (Nat.le_succ mhat)).1 (3 * ρ) 1 le_rfl (by omega)).mono_exponent
      (bootstrapBeta_one_le_gamma_sub_one hr)
    refine tendsto_measureReal_zero_of_eventually_subset
      ((powerUpper_def ..).mp hpu 1 zero_lt_one) ?_
    filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound (half_pos hε)] with p hp hb ξ₀ hξ
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg (n p))] at hb
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), one_mul]
    exact hb.trans hξ
  have hE₃ : Tendsto (fun p ↦ (μ p).real (E₃ p)) smallProbFilter (nhds 0) := by
    have hdiv_zero : Tendsto (fun p : unitInterval ↦ (p : ℝ) / (ε / 2))
        smallProbFilter (nhds 0) := by
      have h0 : Tendsto (fun p : unitInterval ↦ (p : ℝ)) smallProbFilter (nhds 0) :=
        tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds
      simpa using h0.div_const (ε / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn1] with p hpn
    exact prob_initial_black_density_le hpn p (half_pos hε)
  have hsum : Tendsto (fun p ↦ (μ p).real (E₁ p) + (μ p).real (E₂ p) + (μ p).real (E₃ p))
      smallProbFilter (nhds 0) := by
    simpa using (hE₁.add hE₂).add hE₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn1] with p hpn
  have hsub : {ξ₀ : Set (ℤ × ℤ) | ε * (n p : ℝ) ^ 2 ≤
      ((crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard : ℝ)} ⊆
      (E₁ p ∪ E₂ p) ∪ E₃ p := by
    intro ξ₀ hge
    by_contra hnot
    have h1 : bpCompDeltaClumpCountD r ρ (n p) (3 * ρ) ξ₀ (mhat + 1) 1 = 0 :=
      not_ne_iff.mp fun h ↦ hnot (Or.inl (Or.inl h))
    have h2 : (bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 : ℝ) < (ε / 2) * (n p : ℝ) :=
      lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inr h))
    have h3 : ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ) < (ε / 2) * (n p : ℝ) ^ 2 :=
      lt_of_not_ge fun h ↦ hnot (Or.inr h)
    have hstab := bpCompState_eq_of_delta_one_eq_zero h1
    have hdom := crossGrowthPeriodicInf_subset_bpComp_of_eq hstab
    have hfin_box : (latticeBox2D (n p) : Set (ℤ × ℤ)).Finite := (latticeBox2D (n p)).finite_toSet
    have hfin_u : ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))) ∪
        bpCompBlueSet (n p) (bpCompState r ρ (n p) ξ₀ mhat).1
          (bpCompState r ρ (n p) ξ₀ mhat).2).Finite :=
      (hfin_box.subset Set.inter_subset_right).union
        (hfin_box.subset fun x hx ↦ (mem_bpCompBlueSet.mp hx).1)
    have hncard_le : (crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard ≤
        (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard +
        n p * bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 := by
      calc
        (crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard
          ≤ ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))) ∪
              bpCompBlueSet (n p) (bpCompState r ρ (n p) ξ₀ mhat).1
                (bpCompState r ρ (n p) ξ₀ mhat).2).ncard := Set.ncard_le_ncard hdom hfin_u
        _ ≤ (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard +
            (bpCompBlueSet (n p) (bpCompState r ρ (n p) ξ₀ mhat).1
              (bpCompState r ρ (n p) ξ₀ mhat).2).ncard := Set.ncard_union_le _ _
        _ ≤ (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard +
            n p * (#(bpCompState r ρ (n p) ξ₀ mhat).1 + #(bpCompState r ρ (n p) ξ₀ mhat).2) :=
            Nat.add_le_add_left (card_bpCompBlueSet_le _ _ _) _
        _ = (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard +
            n p * bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 := by
            rw [bpCompClumpCountD_one]
    have hncard_R : ((crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard : ℝ) ≤
        ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ) +
        (n p : ℝ) * (bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 : ℝ) := by
      exact_mod_cast hncard_le
    have hnp_pos : (0 : ℝ) < (n p : ℝ) := Nat.cast_pos.mpr hpn
    have hblue_lt : (n p : ℝ) * (bpCompClumpCountD r ρ (n p) (3 * ρ) ξ₀ mhat 1 : ℝ) <
        (ε / 2) * (n p : ℝ) ^ 2 := by nlinarith
    linarith [show ε * (n p : ℝ) ^ 2 ≤
      ((crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard : ℝ) from hge]
  calc
    (μ p).real {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
        ((crossGrowthPeriodicInf (bootstrapZeroSet r) ρ (n p) ξ₀).ncard : ℝ)}
      ≤ (μ p).real ((E₁ p ∪ E₂ p) ∪ E₃ p) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (μ p).real (E₁ p ∪ E₂ p) + (μ p).real (E₃ p) := measureReal_union_le _ _
    _ ≤ (μ p).real (E₁ p) + (μ p).real (E₂ p) + (μ p).real (E₃ p) :=
        add_le_add (measureReal_union_le _ _) le_rfl

/-- **`\label{lemma-bp-lower}` (box non-spanning form)**: for $r \ge 2$ and
$p^{-(\gamma - 1)} \ll n(p) \ll p^{-\gamma}$, $\mathbb{P}(B_{n(p)} \text{ spanned}) \to 0$ as
$p \to 0^+$. -/
theorem lemma_bp_lower_isBoxSpanned {r ρ : ℕ} (hr : 2 ≤ r) {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(bootstrapGamma r - 1))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) :
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpanned (bootstrapZeroSet r) ρ (n p) ξ₀})
      smallProbFilter (nhds 0) :=
  not_isBoxSpanned_prob_tendsto_zero_of_periodic_density (isLowerSet_bootstrapZeroSet r) ρ
    (eventually_one_le_of_rpow_isLittleO hr hn_lb)
    (periodic_density_tendsto_zero_bootstrapZeroSet hr hn_lb hn_ub)

/-- **`\label{lemma-bp-lower}` (hitting-time tail form)**: for $r \ge 2$, $\rho \ge 1$, and any
eventually nonnegative scale $t \ll p^{-\gamma}$, $\mathbb{P}(T \le t(p)) \to 0$ as $p \to 0^+$. -/
theorem lemma_bp_lower_hitTime {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 1 ≤ ρ) {t : unitInterval → ℝ}
    (ht_nn : ∀ᶠ p in smallProbFilter, 0 ≤ t p)
    (ht_o : t =o[smallProbFilter] fun p : unitInterval ↦ (p : ℝ) ^ (-bootstrapGamma r)) :
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealLeReal (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞) (t p)})
      smallProbFilter (nhds 0) := by
  let γ := bootstrapGamma r
  have hγ1 : 1 ≤ γ := one_le_bootstrapGamma hr
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  let n : unitInterval → ℕ := fun p ↦
    ⌊(p : ℝ) ^ (-(γ - 1 / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2⌋₊
  have hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - 1))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hp_half :=
      (tendsto_rpow_pos_zero_smallProbFilter (by norm_num : (0 : ℝ) < 1 / 2)).eventually
        (gt_mem_nhds hc)
    filter_upwards [eventually_pos_smallProbFilter, ht_nn, hp_half] with p hp hpt hlt
    have hfl : (p : ℝ) ^ (-(γ - 1 / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 < (n p : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn_ge : (p : ℝ) ^ (-(γ - 1 / 2)) ≤ (n p : ℝ) := by nlinarith
    have hmul_id : (p : ℝ) ^ (-(γ - 1)) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(γ - 1 / 2)) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg (n p)), hmul_id]
    calc
      (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(γ - 1 / 2))
        ≤ c * (p : ℝ) ^ (-(γ - 1 / 2)) :=
          mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hp _).le
      _ ≤ c * (n p : ℝ) := mul_le_mul_of_nonneg_left hn_ge hc.le
  have hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-γ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have h1 := (tendsto_rpow_pos_zero_smallProbFilter (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (gt_mem_nhds (by positivity : 0 < c / 3))
    have h2 := ht_o.bound (by positivity : 0 < c / (6 * (ρ : ℝ)))
    have h3 := (tendsto_rpow_pos_zero_smallProbFilter (by linarith : 0 < γ)).eventually
      (gt_mem_nhds (by positivity : 0 < c / (3 * (2 * (ρ : ℝ) + 2))))
    filter_upwards [eventually_pos_smallProbFilter, ht_nn, h1, h2, h3] with p hp hpt hp1 hp2 hp3
    have hfl : (n p : ℝ) ≤ (p : ℝ) ^ (-(γ - 1 / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 :=
      Nat.floor_le (by positivity)
    have hterm1 : (p : ℝ) ^ (-(γ - 1 / 2)) ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      have hid : (p : ℝ) ^ (-(γ - 1 / 2)) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right hp1.le (Real.rpow_pos_of_pos hp _).le
    have hterm2 : 2 * (ρ : ℝ) * t p ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      rw [Real.norm_of_nonneg hpt, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hp2
      have hmul := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 2 * (ρ : ℝ))
      have hcoef : 2 * (ρ : ℝ) * (c / (6 * (ρ : ℝ)) * (p : ℝ) ^ (-γ)) =
          (c / 3) * (p : ℝ) ^ (-γ) := by field_simp; ring
      linarith
    have hterm3 : 2 * (ρ : ℝ) + 2 ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      have hmul := mul_le_mul_of_nonneg_right hp3.le (Real.rpow_pos_of_pos hp (-γ)).le
      have hmul_id : (p : ℝ) ^ γ * (p : ℝ) ^ (-γ) = 1 := by
        rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
      rw [hmul_id] at hmul
      have hden_pos : (0 : ℝ) < 2 * (ρ : ℝ) + 2 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hmul hden_pos.le
      have hcoef : (2 * (ρ : ℝ) + 2) * (c / (3 * (2 * (ρ : ℝ) + 2)) * (p : ℝ) ^ (-γ)) =
          (c / 3) * (p : ℝ) ^ (-γ) := by field_simp
      linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (n p)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
    linarith
  have hn1 := eventually_one_le_of_rpow_isLittleO hr hn_lb
  have hdens := periodic_density_tendsto_zero_bootstrapZeroSet (ρ := ρ) hr hn_lb hn_ub
  have hwhp := withHighProb_crossOriginHitTime_ge_of_periodic_density hρ hn1 hdens
  have hm_hit : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
      ennrealGeReal (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞)
        ((n p : ℝ) / (2 * (ρ : ℝ)))} := fun p ↦
    measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) _
  have hcompl := (withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_hit)).mp hwhp
  refine tendsto_measureReal_zero_of_eventually_subset hcompl ?_
  filter_upwards [eventually_pos_smallProbFilter, ht_nn] with p hp hpt ξ₀ hle hge
  have hfl : (p : ℝ) ^ (-(γ - 1 / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 < (n p : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt : t p < (n p : ℝ) / (2 * (ρ : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hp_pos := Real.rpow_pos_of_pos hp (-(γ - 1 / 2))
    linarith
  exact not_ennrealLeReal_of_ennrealGeReal_of_lt hlt hge hle

/-- **`\label{lemma-bp-lower}` (`StochGe` at critical scale)**: for $r \ge 2$ and $\rho \ge 1$,
$T \gtrsim p^{-\gamma_c(r)}$. -/
theorem stochGe_crossOriginHitTime_bootstrapZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-bootstrapGamma r) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ht_o
  exact lemma_bp_lower_hitTime hr hρ ht_nn ht_o

/-- **`\label{lemma-bp-lower}` (`IsLowerPower` form)**: for $r \ge 2$ and $\rho \ge 1$,
$\gamma_c(r)$ is a lower power for threshold-$r$ bootstrap percolation. -/
theorem isLowerPower_bootstrapZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 1 ≤ ρ) :
    IsLowerPower (bootstrapZeroSet r) ρ (bootstrapGamma r) := by
  rw [isLowerPower_def]
  refine ⟨bootstrapGamma_pos (by omega), fun ε hε ↦ ?_⟩
  refine (stochGe_crossOriginHitTime_bootstrapZeroSet hr hρ).mono_scale ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)

end BootstrapLowerMain

end Papers.arxiv_2305_04378

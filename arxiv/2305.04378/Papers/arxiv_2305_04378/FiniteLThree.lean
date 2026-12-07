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

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2305_04378.FiniteLCore
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.ZeroSets

import Papers.arxiv_2305_04378.FiniteLOne

/-!
# Slow Dynamics with Saturation and Lemma `\label{lemma-L3}`

This module develops the slow periodic dynamics with $M$-saturated lines used in the lower bounds
for symmetric finite L-shaped diagrams (`\label{lemma-L2}` and `\label{lemma-L3}`), and proves
Lemma `\label{lemma-L3}` (including the sharp $s \ge 2$ lower-bound repair and the $s = 1$
counterexample) under standard Lean axioms:

- **Slow dynamics with saturation**: `SlowSatState`, `IsValidSlowSatRun`, `slowSatRun`,
  termination and dominance over `crossGrowthPeriodicInf` (`exists_slowSatRun_stable`),
  swap symmetry (`IsValidSlowSatRun.swap`), and the backward black-site trace lemmas
  (`exists_black_vert_card_of_mem_slowSatA`, `exists_black_horiz_card_of_mem_slowSatA`).
- **Lemma `\label{lemma-L3}`**: For `finiteLZeroSet r s s` (minimal counts $(0, r)$, $(s, s)$,
  $(r, 0)$):
  - Upper power $\gamma_u = r s / (s + 1)$ for $1 \le s < r \le \rho$
    (`isUpperPower_finiteLZeroSet_symm`).
  - Lower power $\gamma_\ell = \hat m (r - \hat m + 1) / (1 + \hat m)$ with
    $\hat m = \min(\lfloor (-1 + \sqrt{4 r + 9}) / 2 \rfloor, \lfloor s / 2 \rfloor)$ for
    $2 \le s < r$ and $1 \le \rho$ (`isLowerPower_finiteLZeroSet_symm`).
  - Counterexample at $s = 1$: $\hat m = 0$, $\gamma_\ell = 0$, and
    `not_isLowerPower_finiteLZeroSet_s_one`.

## Main declarations

- `Papers.arxiv_2305_04378.SlowSatState`, `Papers.arxiv_2305_04378.IsValidSlowSatRun`,
  `Papers.arxiv_2305_04378.slowSatRun`,
  `Papers.arxiv_2305_04378.exists_slowSatRun_stable`,
  `Papers.arxiv_2305_04378.exists_black_vert_card_of_mem_slowSatA`,
  `Papers.arxiv_2305_04378.exists_black_horiz_card_of_mem_slowSatA`.
- `Papers.arxiv_2305_04378.finiteL3HatM`, `Papers.arxiv_2305_04378.finiteL3LowerGamma`,
  `Papers.arxiv_2305_04378.finiteL3UpperGamma`,
  `Papers.arxiv_2305_04378.isUpperPower_finiteLZeroSet_symm`,
  `Papers.arxiv_2305_04378.isLowerPower_finiteLZeroSet_symm`,
  `Papers.arxiv_2305_04378.not_isLowerPower_finiteLZeroSet_s_one`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2305_04378

public section

/-! ### 1. Slow periodic dynamics with $M$-saturated lines -/

section SlowSatDynamics

/-- **Vertical backward black-site trace lemma**: in any valid slow saturation run with
$2 r \rho + 1 \le M$, if a non-black site $z \in A_t \setminus A_0$ enters at step $t_z < t$, then
column $z.1$ contains at least $s - h$ black sites in $A_0$ off $H_{t_z}$ within vertical torus
distance $(r - 1) \rho$ of $z.2$, where $h$ is the number of saturated horizontal lines in
$H_{t_z}$ within distance $r \rho$ of $z.2$. -/
theorem exists_black_vert_card_of_mem_slowSatA {r s ρ n M : ℕ} (hs : 1 ≤ s) (hsr : s < r)
    (hn : 1 ≤ n) (hM : 2 * r * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ (f t).occA) (hz0 : z ∉ (f 0).occA) :
    ∃ t_z < t, z ∉ (f t_z).occA ∧ z ∈ (f (t_z + 1)).occA ∧
      ∃ K : Finset (ℤ × ℤ), K ⊆ (f 0).occA ∧
        #K = s - #((f t_z).horizH.filter fun y ↦ torusDist n y z.2 ≤ r * ρ) ∧
        ∀ b ∈ K, b.1 = z.1 ∧ b.2 ∉ (f t_z).horizH ∧ torusDist n b.2 z.2 ≤ (r - 1) * ρ := by
  classical
  obtain ⟨t_z, ht_z_lt, hz_not, hz_succ, hnoH_z, hnoV_z, hzB, hzE, _⟩ :=
    hf.exists_occA_entry hz hz0
  refine ⟨t_z, ht_z_lt, hz_not, hz_succ, ?_⟩
  let H_near := (f t_z).horizH.filter fun y ↦ torusDist n y z.2 ≤ r * ρ
  let h : ℕ := #H_near
  have h2ρM : 2 * ρ + 1 ≤ M := by
    have : 2 * ρ ≤ 2 * r * ρ := Nat.mul_le_mul_right ρ (by omega)
    omega
  have hz_notH : z.2 ∉ (f t_z).horizH := fun hy ↦
    hzE (mem_slowSatState_eff.mpr (Or.inr ⟨hzB, Or.inl hy⟩))
  have hz_notV : z.1 ∉ (f t_z).vertV := fun hx ↦
    hzE (mem_slowSatState_eff.mpr (Or.inr ⟨hzB, Or.inr hx⟩))
  have hzI := mem_latticeBox2D.mp hzB
  -- Invariant for a vertical witness set `W` in column `z.1` built backwards from `z`.
  let Good (W : Finset (ℤ × ℤ)) : Prop :=
    z ∈ W ∧ W ⊆ (f (t_z + 1)).occA ∧ (∀ w ∈ W, w ≠ z → w ∈ (f t_z).occA) ∧
    (∀ w ∈ W, w.1 = z.1 ∧ w.2 ∉ (f t_z).horizH ∧ torusDist n w.2 z.2 ≤ (#W - 1) * ρ)
  have hGood_step : ∀ W : Finset (ℤ × ℤ), Good W → #W ≤ r →
      #(W ∩ (f 0).occA) < s - h → ∃ v ∉ W, Good (insert v W) := by
    intro W ⟨hzW, hWsub, hWprev, hWprop⟩ hWle hsmall
    have hne : (W \ (f 0).occA).Nonempty := ⟨z, Finset.mem_sdiff.mpr ⟨hzW, hz0⟩⟩
    let entry : ℤ × ℤ → ℕ := fun u ↦
      if hu : ∃ k, u ∈ (f k).occA then Nat.find hu else 0
    obtain ⟨u, hu_sdiff, hu_min⟩ := (W \ (f 0).occA).exists_min_image entry hne
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu_sdiff).1
    have hu0 : u ∉ (f 0).occA := (Finset.mem_sdiff.mp hu_sdiff).2
    have hu_occ : u ∈ (f (t_z + 1)).occA := hWsub huW
    have hu_ex : ∃ k, u ∈ (f k).occA := ⟨t_z + 1, hu_occ⟩
    have hentry_u : entry u = Nat.find hu_ex := dite_eq_left hu_ex
    have hu_pos : 1 ≤ entry u := by
      rw [hentry_u]
      rcases Nat.eq_zero_or_pos (Nat.find hu_ex) with h0 | hp
      · have hspec := Nat.find_spec hu_ex; rw [h0] at hspec; exact absurd hspec hu0
      · exact hp
    have hu_le_tz : entry u ≤ t_z + 1 := by rw [hentry_u]; exact Nat.find_min' hu_ex hu_occ
    let t_u : ℕ := entry u - 1
    have ht_u_le : t_u ≤ t_z := by omega
    have hu_not_tu : u ∉ (f t_u).occA := by
      have := Nat.find_min hu_ex (by omega : t_u < Nat.find hu_ex)
      exact this
    have hu_in_succ : u ∈ (f (t_u + 1)).occA := by
      have : t_u + 1 = Nat.find hu_ex := by omega
      rw [this]; exact Nat.find_spec hu_ex
    -- Extract step `t_u` properties: it must be a site-occupation step adding `u`.
    obtain ⟨hnoH_u, hnoV_u, huB, huE, hnotZ_u⟩ :
        (∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t_u).horizH → ¬ IsHorizMSat r n M ((f t_u).eff n) y) ∧
        (∀ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t_u).vertV → ¬ IsVertMSat r n M ((f t_u).eff n) x) ∧
        u ∈ latticeBox2D n ∧ u ∉ (f t_u).eff n ∧
        (crossPeriodicHorizCount ρ n u ((f t_u).eff n),
          crossPeriodicVertCount ρ n u ((f t_u).eff n)) ∉ finiteLZeroSet r s s := by
      rcases ((isValidSlowSatRun_def ..).mp hf).2.2 t_u with
        h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, h2, z', hz'B, hz'E, hz'Z, h⟩
      · rw [h] at hu_in_succ; exact absurd hu_in_succ hu_not_tu
      · rw [h] at hu_in_succ; exact absurd hu_in_succ hu_not_tu
      · rw [h] at hu_in_succ; exact absurd hu_in_succ hu_not_tu
      · rw [h] at hu_in_succ
        have huz' : u = z' := by
          rcases Finset.mem_insert.mp hu_in_succ with rfl | h'
          · rfl
          · exact absurd h' hu_not_tu
        subst huz'; exact ⟨h1, h2, hz'B, hz'E, hz'Z⟩
    have huI := mem_latticeBox2D.mp huB
    have hu_notH : u.2 ∉ (f t_u).horizH := fun hy ↦
      huE (mem_slowSatState_eff.mpr (Or.inr ⟨huB, Or.inl hy⟩))
    have hu_notV : u.1 ∉ (f t_u).vertV := fun hx ↦
      huE (mem_slowSatState_eff.mpr (Or.inr ⟨huB, Or.inr hx⟩))
    have hu_lt : crossPeriodicHorizCount ρ n u ((f t_u).eff n) < r := by
      by_contra hge; push Not at hge
      apply hnoH_u u.2 (Finset.mem_Ico.mpr huI.2) hu_notH
      refine (isHorizMSat_def ..).mpr ⟨(u.1 - (ρ : ℤ)) % (n : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Ico]; have hn' : (0 : ℤ) < (n : ℤ) := by omega
        exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
      · rw [crossPeriodicHorizCount_def] at hge
        exact hge.trans (Set.ncard_le_ncard
          (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr
            (periodicHorizNhd_subset_torusInterval hn h2ρM huB)))
          ((torusInterval n _ M ×ˢ ({u.2} : Finset ℤ)).finite_toSet.inter_of_left _))
    have hv_lt : crossPeriodicVertCount ρ n u ((f t_u).eff n) < r := by
      by_contra hge; push Not at hge
      apply hnoV_u u.1 (Finset.mem_Ico.mpr huI.1) hu_notV
      refine (isVertMSat_def ..).mpr ⟨(u.2 - (ρ : ℤ)) % (n : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Ico]; have hn' : (0 : ℤ) < (n : ℤ) := by omega
        exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
      · rw [crossPeriodicVertCount_def] at hge
        exact hge.trans (Set.ncard_le_ncard
          (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr
            (periodicVertNhd_subset_torusInterval hn h2ρM huB)))
          ((({u.1} : Finset ℤ) ×ˢ torusInterval n _ M).finite_toSet.inter_of_left _))
    rw [mem_finiteLZeroSet] at hnotZ_u
    have hv_ge : s ≤ crossPeriodicVertCount ρ n u ((f t_u).eff n) := by omega
    -- Convert vertical neighbors in `eff t_u` to a Finset.
    let N_u : Finset (ℤ × ℤ) := (crossPeriodicVertNhd ρ n u).filter (· ∈ (f t_u).eff n)
    have hNu_card : s ≤ #N_u := by
      rw [crossPeriodicVertCount_def] at hv_ge
      have hset : (N_u : Set (ℤ × ℤ)) =
          (crossPeriodicVertNhd ρ n u : Set (ℤ × ℤ)) ∩ (f t_u).eff n := by
        ext w; simp [N_u]
      rwa [← hset, Set.ncard_coe_finset] at hv_ge
    obtain ⟨hu1, _, hudist⟩ := hWprop u huW
    have hNu_prop : ∀ v ∈ N_u, v.1 = z.1 ∧ torusDist n v.2 z.2 ≤ #W * ρ := by
      intro v hv
      have hvN := (Finset.mem_filter.mp hv).1
      rw [crossPeriodicVertNhd_def, Finset.mem_image] at hvN
      rcases hvN with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      have hv1 : u.1 % (n : ℤ) = z.1 := by rw [Int.emod_eq_of_lt huI.1.1 huI.1.2, hu1]
      have hdv : torusDist n ((u.2 + j) % (n : ℤ)) u.2 ≤ ρ := by
        rw [torusDist_emod_left, torusDist_comm]
        exact (torusDist_add_le hn u.2 j).trans (by omega)
      refine ⟨hv1, ?_⟩
      have hWpos : 1 ≤ #W := Finset.card_pos.mpr ⟨z, hzW⟩
      calc
        torusDist n ((u.2 + j) % (n : ℤ)) z.2
          ≤ torusDist n ((u.2 + j) % (n : ℤ)) u.2 + torusDist n u.2 z.2 :=
            torusDist_triangle hn _ _ _
        _ ≤ ρ + (#W - 1) * ρ := Nat.add_le_add hdv hudist
        _ = #W * ρ := by
            have : 1 + (#W - 1) = #W := by omega
            calc ρ + (#W - 1) * ρ = (1 + (#W - 1)) * ρ := by ring
              _ = #W * ρ := by rw [this]
    -- Split `N_u` by whether `v.2 ∈ (f t_z).horizH`.
    let N_H := N_u.filter fun v ↦ v.2 ∈ (f t_z).horizH
    let N_rest := N_u.filter fun v ↦ v.2 ∉ (f t_z).horizH
    have hNH_le : #N_H ≤ h := by
      have himg : N_H.image Prod.snd ⊆ H_near := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        obtain ⟨hvNu, hvH⟩ := Finset.mem_filter.mp hv
        have hd := (hNu_prop v hvNu).2
        refine Finset.mem_filter.mpr ⟨hvH, hd.trans (Nat.mul_le_mul_right ρ hWle)⟩
      have hinj : Set.InjOn Prod.snd (N_H : Set (ℤ × ℤ)) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
        have h1 := (hNu_prop v₁ (Finset.mem_filter.mp hv₁).1).1
        have h2 := (hNu_prop v₂ (Finset.mem_filter.mp hv₂).1).1
        exact Prod.ext (h1.trans h2.symm) heq
      calc
        #N_H = #(N_H.image Prod.snd) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #H_near := Finset.card_le_card himg
    have hNrest_card : s - h ≤ #N_rest := by
      have hpart := Finset.card_filter_add_card_filter_not (s := N_u)
        (p := fun v ↦ v.2 ∈ (f t_z).horizH)
      dsimp only [N_H, N_rest] at hNH_le ⊢; omega
    -- Every `v ∈ N_rest` lies in `(f t_u).occA`.
    have hNrest_occ : ∀ v ∈ N_rest, v ∈ (f t_u).occA := by
      intro v hv
      obtain ⟨hvNu, hv_notH⟩ := Finset.mem_filter.mp hv
      have hvE := (Finset.mem_filter.mp hvNu).2
      rcases mem_slowSatState_eff.mp hvE with hvA | ⟨_, hvH | hvV⟩
      · exact hvA
      · exact absurd (hf.horizH_mono ht_u_le hvH) hv_notH
      · rw [(hNu_prop v hvNu).1, ← hu1] at hvV; exact absurd hvV hu_notV
    -- Any `v ∈ N_rest ∩ W` must be in `W ∩ (f 0).occA` by minimality of `entry u`.
    have hinter_sub : N_rest ∩ W ⊆ W ∩ (f 0).occA := by
      intro v hv
      obtain ⟨hvR, hvW⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_inter.mpr ⟨hvW, ?_⟩
      by_contra hv0
      have hv_tu : v ∈ (f t_u).occA := hNrest_occ v hvR
      have hv_ex : ∃ k, v ∈ (f k).occA := ⟨t_u, hv_tu⟩
      have hv_entry : entry v ≤ t_u := by
        dsimp only [entry]; rw [dite_eq_left hv_ex]; exact Nat.find_min' hv_ex hv_tu
      have hmin := hu_min v (Finset.mem_sdiff.mpr ⟨hvW, hv0⟩)
      omega
    have hcard_lt : #(N_rest ∩ W) < #N_rest :=
      (Finset.card_le_card hinter_sub).trans_lt (hsmall.trans_le hNrest_card)
    obtain ⟨v, hvR, hvW⟩ : ∃ v ∈ N_rest, v ∉ W := by
      by_contra hall; push Not at hall
      have hsub : N_rest ⊆ N_rest ∩ W := fun v hv ↦ Finset.mem_inter.mpr ⟨hv, hall v hv⟩
      have := Finset.card_le_card hsub; omega
    refine ⟨v, hvW, Finset.mem_insert_of_mem hzW, ?_, ?_, ?_⟩
    · refine Finset.insert_subset ?_ hWsub
      exact hf.occA_mono (by omega : t_u ≤ t_z + 1) (hNrest_occ v hvR)
    · intro w hw hne'
      rcases Finset.mem_insert.mp hw with rfl | hwW
      · exact hf.occA_mono ht_u_le (hNrest_occ w hvR)
      · exact hWprev w hwW hne'
    · intro w hw
      have hcard_ins : #(insert v W) = #W + 1 := Finset.card_insert_of_notMem hvW
      rcases Finset.mem_insert.mp hw with rfl | hwW
      · obtain ⟨hvNu, hv_notH⟩ := Finset.mem_filter.mp hvR
        obtain ⟨hv1, hvdist⟩ := hNu_prop w hvNu
        refine ⟨hv1, hv_notH, ?_⟩
        rw [hcard_ins]; simpa using hvdist
      · obtain ⟨hw1, hwH, hwdist⟩ := hWprop w hwW
        refine ⟨hw1, hwH, hwdist.trans (Nat.mul_le_mul_right ρ ?_)⟩
        rw [hcard_ins]; omega
  -- A `Good` set of cardinality `r + 1` is impossible because it makes column `z.1` `M`-saturated.
  have hGood_ne_succ : ∀ W : Finset (ℤ × ℤ), Good W → #W ≠ r + 1 := by
    intro W ⟨hzW, _, hWprev, hWprop⟩ hcard
    have hcard_er : #(W.erase z) = r := by rw [Finset.card_erase_of_mem hzW, hcard]; omega
    have hsat : IsVertMSat r n M ((f t_z).eff n) z.1 := by
      refine (isVertMSat_def ..).mpr ⟨(z.2 - (r * ρ : ℕ) : ℤ) % (n : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Ico]; have hn' : (0 : ℤ) < (n : ℤ) := by omega
        exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
      · have hsub : ((W.erase z : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
            ((({z.1} : Finset ℤ) ×ˢ
              torusInterval n ((z.2 - (r * ρ : ℕ) : ℤ) % (n : ℤ)) M : Finset (ℤ × ℤ)) :
              Set (ℤ × ℤ)) ∩ (f t_z).eff n := by
          intro w hw
          obtain ⟨hne, hwW⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
          have hw_occ : w ∈ (f t_z).occA := hWprev w hwW hne
          refine ⟨?_, mem_slowSatState_eff.mpr (Or.inl hw_occ)⟩
          obtain ⟨hw1, _, hwdist⟩ := hWprop w hwW
          rw [hcard] at hwdist
          have hwB := (((isValidSlowSatRun_def ..).mp hf).2.1 t_z).1 hw_occ
          have hwI := mem_latticeBox2D.mp hwB
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton]
          refine ⟨hw1, ?_⟩
          rw [torusInterval_emod_start, ← Int.emod_eq_of_lt hwI.2.1 hwI.2.2]
          have hd' : torusDist n z.2 w.2 ≤ r * ρ := by rw [torusDist_comm]; simpa using hwdist
          exact torusInterval_mono_len n _ (by rw [← Nat.mul_assoc]; exact hM)
            (mem_torusInterval_of_torusDist_le hn hd')
        calc
          r = #(W.erase z) := hcard_er.symm
          _ = ((W.erase z : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ _ := Set.ncard_le_ncard hsub
              ((({z.1} : Finset ℤ) ×ˢ torusInterval n _ M).finite_toSet.inter_of_left _)
    exact hnoV_z z.1 (Finset.mem_Ico.mpr hzI.1) hz_notV hsat
  -- Induct on `d = r - #W` to find a `Good` set with `s - h ≤ #(W ∩ (f 0).occA)`.
  have hex_good : ∀ d : ℕ, ∀ W : Finset (ℤ × ℤ), Good W → #W ≤ r → r - #W ≤ d →
      ∃ W' : Finset (ℤ × ℤ), Good W' ∧ #W' ≤ r ∧ s - h ≤ #(W' ∩ (f 0).occA) := by
    intro d; induction d with
    | zero =>
      intro W hGW hWle hdiff
      by_cases hge : s - h ≤ #(W ∩ (f 0).occA)
      · exact ⟨W, hGW, hWle, hge⟩
      · obtain ⟨v, hvW, hG'⟩ := hGood_step W hGW hWle (lt_of_not_ge hge)
        exfalso
        apply hGood_ne_succ (insert v W) hG'
        rw [Finset.card_insert_of_notMem hvW]; omega
    | succ d ih =>
      intro W hGW hWle hdiff
      by_cases hge : s - h ≤ #(W ∩ (f 0).occA)
      · exact ⟨W, hGW, hWle, hge⟩
      · obtain ⟨v, hvW, hG'⟩ := hGood_step W hGW hWle (lt_of_not_ge hge)
        have hcard' : #(insert v W) = #W + 1 := Finset.card_insert_of_notMem hvW
        have hle' : #(insert v W) ≤ r := by
          have := hGood_ne_succ (insert v W) hG'; omega
        exact ih (insert v W) hG' hle' (by omega)
  have hGood_sing : Good {z} := by
    refine ⟨Finset.mem_singleton_self z, Finset.singleton_subset_iff.mpr hz_succ,
      fun w hw hne ↦ absurd (Finset.mem_singleton.mp hw) hne, fun w hw ↦ ?_⟩
    rw [Finset.mem_singleton.mp hw]; exact ⟨rfl, hz_notH, by simp⟩
  obtain ⟨W, hGW, hWle, hWcard⟩ := hex_good r {z} hGood_sing (by simp; omega) (by simp)
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hWcard
  refine ⟨K, fun b hb ↦ (Finset.mem_inter.mp (hKsub hb)).2, hKcard, fun b hb ↦ ?_⟩
  have hbW : b ∈ W := (Finset.mem_inter.mp (hKsub hb)).1
  obtain ⟨hb1, hbH, hbdist⟩ := hGW.2.2.2 b hbW
  exact ⟨hb1, hbH, hbdist.trans (Nat.mul_le_mul_right ρ (by omega))⟩

/-- **Horizontal backward black-site trace lemma**: symmetric counterpart of
`exists_black_vert_card_of_mem_slowSatA`, obtained via `IsValidSlowSatRun.swap`. -/
theorem exists_black_horiz_card_of_mem_slowSatA {r s ρ n M : ℕ} (hs : 1 ≤ s) (hsr : s < r)
    (hn : 1 ≤ n) (hM : 2 * r * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ (f t).occA) (hz0 : z ∉ (f 0).occA) :
    ∃ t_z < t, z ∉ (f t_z).occA ∧ z ∈ (f (t_z + 1)).occA ∧
      ∃ K : Finset (ℤ × ℤ), K ⊆ (f 0).occA ∧
        #K = s - #((f t_z).vertV.filter fun x ↦ torusDist n x z.1 ≤ r * ρ) ∧
        ∀ b ∈ K, b.2 = z.2 ∧ b.1 ∉ (f t_z).vertV ∧ torusDist n b.1 z.1 ≤ (r - 1) * ρ := by
  have hz' : z.swap ∈ (f t).swap.occA := Finset.mem_image_of_mem Prod.swap hz
  have hz0' : z.swap ∉ (f 0).swap.occA := by
    rw [slowSatState_swap_occA, Finset.mem_image]
    rintro ⟨w, hw, hweq⟩
    exact hz0 (Prod.swap_injective hweq ▸ hw)
  obtain ⟨t_z, ht_z, hz_not, hz_succ, K', hK'sub, hK'card, hK'prop⟩ :=
    exists_black_vert_card_of_mem_slowSatA hs hsr hn hM hf.swap hz' hz0'
  refine ⟨t_z, ht_z, ?_, ?_, K'.image Prod.swap, ?_, ?_, ?_⟩
  · intro h; exact hz_not (Finset.mem_image_of_mem Prod.swap h)
  · rcases Finset.mem_image.mp hz_succ with ⟨w, hw, hweq⟩
    exact Prod.swap_injective hweq ▸ hw
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp (hK'sub hw) with ⟨u, hu, rfl⟩
    simpa using hu
  · rw [Finset.card_image_of_injective _ Prod.swap_injective, hK'card]; rfl
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
    exact hK'prop w hw

/-- Union bound over a finite index set `J` for the existence of pairwise disjoint black subsets
$K_i \subseteq B(a, i)$ of cardinalities $d_i$. -/
theorem setBernoulli_real_exists_finset_disjoint_le {α : Type*} (J : Finset α) {m : ℕ}
    (B : α → Fin m → Finset (ℤ × ℤ)) (d : Fin m → ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ : Set (ℤ × ℤ) | ∃ a ∈ J, ∃ K : Fin m → Finset (ℤ × ℤ),
          (∀ i, K i ⊆ B a i ∧ #(K i) = d i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
          Pairwise fun i j ↦ Disjoint (K i) (K j)} ≤
      ∑ a ∈ J, (∏ i : Fin m, (#(B a i) : ℝ) ^ (d i)) * (p : ℝ) ^ (∑ i : Fin m, d i) := by
  let E : α → Set (Set (ℤ × ℤ)) := fun a ↦
    {ξ₀ | ∃ K : Fin m → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ B a i ∧ #(K i) = d i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)}
  have hsub : {ξ₀ : Set (ℤ × ℤ) | ∃ a ∈ J, ∃ K : Fin m → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ B a i ∧ #(K i) = d i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)} = ⋃ a ∈ J, E a := by
    ext ξ₀; simp [E]
  rw [hsub]
  have hfin : ∑ a ∈ J, (setBer((Set.univ : Set (ℤ × ℤ)), p)) (E a) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ a ∈ J, E a)
      ≤ (∑ a ∈ J, (setBer((Set.univ : Set (ℤ × ℤ)), p)) (E a)).toReal :=
        ENNReal.toReal_mono hfin (measure_biUnion_finset_le J E)
    _ = ∑ a ∈ J, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E a) :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ a ∈ J, (∏ i : Fin m, (#(B a i) : ℝ) ^ (d i)) * (p : ℝ) ^ (∑ i : Fin m, d i) :=
        Finset.sum_le_sum fun a _ ↦ setBernoulli_real_exists_disjoint_card_subsets_le (B a) d p

/-- Extract an $r$-element subset of $x$-coordinates inside a `torusInterval` of length $M$ from
`IsHorizMSat`. -/
theorem exists_horizMSat_finset {r n M : ℕ} {S : Set (ℤ × ℤ)} {y : ℤ}
    (hsat : IsHorizMSat r n M S y) :
    ∃ x₀ ∈ Finset.Ico (0 : ℤ) n, ∃ X : Finset ℤ,
      X ⊆ torusInterval n x₀ M ∧ #X = r ∧ ∀ x ∈ X, (x, y) ∈ S := by
  classical
  obtain ⟨x₀, hx₀I, hcard⟩ := (isHorizMSat_def ..).mp hsat
  let F : Finset (ℤ × ℤ) := (torusInterval n x₀ M ×ˢ ({y} : Finset ℤ)).filter (· ∈ S)
  have hFset : (F : Set (ℤ × ℤ)) =
      ((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ S := by
    ext z; simp [F]
  rw [← hFset, Set.ncard_coe_finset] at hcard
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hcard
  have hinj : Set.InjOn Prod.fst (G : Set (ℤ × ℤ)) := fun u hu v hv heq ↦ by
    have hu2 : u.2 = y := Finset.mem_singleton.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (hGsub hu)).1).2
    have hv2 : v.2 = y := Finset.mem_singleton.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (hGsub hv)).1).2
    exact Prod.ext heq (hu2.trans hv2.symm)
  refine ⟨x₀, hx₀I, G.image Prod.fst, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hGsub hz)).1).1
  · rw [Finset.card_image_of_injOn hinj, hGcard]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hzF := Finset.mem_filter.mp (hGsub hz)
    have hz2 : z.2 = y := Finset.mem_singleton.mp (Finset.mem_product.mp hzF.1).2
    have hzeq : (z.1, y) = z := Prod.ext rfl hz2.symm
    exact hzeq ▸ hzF.2

/-- Extract an $r$-element subset of $y$-coordinates inside a `torusInterval` of length $M$ from
`IsVertMSat`. -/
theorem exists_vertMSat_finset {r n M : ℕ} {S : Set (ℤ × ℤ)} {x : ℤ}
    (hsat : IsVertMSat r n M S x) :
    ∃ y₀ ∈ Finset.Ico (0 : ℤ) n, ∃ Y : Finset ℤ,
      Y ⊆ torusInterval n y₀ M ∧ #Y = r ∧ ∀ y ∈ Y, (x, y) ∈ S := by
  have hsat' : IsHorizMSat r n M (Prod.swap '' S) x := (isHorizMSat_swap_iff ..).mpr hsat
  obtain ⟨y₀, hy₀I, Y, hYsub, hYcard, hYmem⟩ := exists_horizMSat_finset hsat'
  refine ⟨y₀, hy₀I, Y, hYsub, hYcard, fun y hy ↦ ?_⟩
  rcases hYmem y hy with ⟨w, hw, hweq⟩
  have : w = (x, y) := by
    have := congrArg Prod.swap hweq
    simpa using this
  exact this ▸ hw

/-- Measurability of the finite-union event that there exist pairwise disjoint black subsets
$K_i \subseteq F_i$ of prescribed sizes $d_i$. -/
theorem measurableSet_exists_disjoint_card_subsets {m : ℕ}
    (F : Fin m → Finset (ℤ × ℤ)) (d : Fin m → ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | ∃ K : Fin m → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ F i ∧ #(K i) = d i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)} := by
  classical
  let P : Finset (Fin m → Finset (ℤ × ℤ)) :=
    (Fintype.piFinset fun i ↦ (F i).powersetCard (d i)).filter
      fun K ↦ Pairwise fun i j ↦ Disjoint (K i) (K j)
  have heq : {ξ₀ : Set (ℤ × ℤ) | ∃ K : Fin m → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ F i ∧ #(K i) = d i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)} =
      ⋃ K ∈ P, {ξ₀ : Set (ℤ × ℤ) | ((Finset.univ.biUnion K : Finset (ℤ × ℤ)) : Set _) ⊆ ξ₀} := by
    ext ξ₀
    simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_powersetCard, exists_prop]
    constructor
    · rintro ⟨K, hK, hD⟩
      refine ⟨K, ⟨fun i ↦ ⟨(hK i).1, (hK i).2.1⟩, hD⟩, fun z hz ↦ ?_⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨i, _, hzi⟩
      exact (hK i).2.2 (Finset.mem_coe.mpr hzi)
    · rintro ⟨K, ⟨hK, hD⟩, hsub⟩
      exact ⟨K, fun i ↦ ⟨(hK i).1, (hK i).2, fun z hz ↦
        hsub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))⟩, hD⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet P) fun K _ ↦
    ProbabilityTheory.measurableSet_subset_finset (Finset.univ.biUnion K)

end SlowSatDynamics

/-! ### 2. Lemma `\label{lemma-L3}`: general symmetric finite L-shape -/

section LemmaL3

/-- Optimal cluster parameter
$\hat m = \min(\lfloor (-1 + \sqrt{4 r + 9}) / 2 \rfloor, \lfloor s / 2 \rfloor)$
in Lemma `\label{lemma-L3}`. -/
noncomputable def finiteL3HatM (r s : ℕ) : ℕ :=
  min ⌊(-1 + Real.sqrt (4 * (r : ℝ) + 9)) / 2⌋₊ (s / 2)

theorem finiteL3HatM_def (r s : ℕ) :
    finiteL3HatM r s = min ⌊(-1 + Real.sqrt (4 * (r : ℝ) + 9)) / 2⌋₊ (s / 2) := by rfl

/-- Lower power $\gamma_\ell = \frac{\hat m (r - \hat m + 1)}{1 + \hat m}$ in
Lemma `\label{lemma-L3}`. -/
noncomputable def finiteL3LowerGamma (r s : ℕ) : ℝ :=
  let m := finiteL3HatM r s
  ((m * (r - m + 1) : ℕ) : ℝ) / ((1 + m : ℕ) : ℝ)

theorem finiteL3LowerGamma_def (r s : ℕ) :
    finiteL3LowerGamma r s =
      ((finiteL3HatM r s * (r - finiteL3HatM r s + 1) : ℕ) : ℝ) /
        ((1 + finiteL3HatM r s : ℕ) : ℝ) := by rfl

/-- Upper power $\gamma_u = \frac{r s}{s + 1}$ in Lemma `\label{lemma-L3}`. -/
noncomputable def finiteL3UpperGamma (r s : ℕ) : ℝ :=
  ((r * s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)

theorem finiteL3UpperGamma_def (r s : ℕ) :
    finiteL3UpperGamma r s = ((r * s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by rfl

/-- When $s = 1$, $\hat m = 0$ (Erratum #2). -/
@[simp]
theorem finiteL3HatM_one (r : ℕ) : finiteL3HatM r 1 = 0 := by
  simp [finiteL3HatM_def]

/-- When $s = 1$, the stated lower power $\gamma_\ell$ vanishes (Erratum #2). -/
@[simp]
theorem finiteL3LowerGamma_one (r : ℕ) : finiteL3LowerGamma r 1 = 0 := by
  simp [finiteL3LowerGamma_def]

/-- Counterexample for Erratum #2: at $s = 1 < 2 = r$, $\gamma_\ell = 0$ is not a valid positive
lower power of `finiteLZeroSet 2 1 1`. -/
theorem not_isLowerPower_finiteLZeroSet_s_one :
    ¬ IsLowerPower (finiteLZeroSet 2 1 1) 2 (finiteL3LowerGamma 2 1) := by
  rw [finiteL3LowerGamma_one, isLowerPower_def]
  intro ⟨hpos, _⟩
  exact lt_irrefl 0 hpos

theorem finiteL3HatM_pos {r s : ℕ} (hs : 2 ≤ s) : 1 ≤ finiteL3HatM r s := by
  rw [finiteL3HatM_def]
  refine le_min ?_ (by omega)
  refine Nat.le_floor ?_
  have h9 : (9 : ℝ) ≤ 4 * (r : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsq : (3 : ℝ) ≤ Real.sqrt (4 * (r : ℝ) + 9) := by
    have h3 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h3]
    exact Real.sqrt_le_sqrt h9
  linarith

theorem finiteL3HatM_le_half (r s : ℕ) : 2 * finiteL3HatM r s ≤ s := by
  have h : finiteL3HatM r s ≤ s / 2 := min_le_right _ _
  omega

theorem finiteL3LowerGamma_pos {r s : ℕ} (hs : 2 ≤ s) :
    0 < finiteL3LowerGamma r s := by
  rw [finiteL3LowerGamma_def]
  have hm1 : 1 ≤ finiteL3HatM r s := finiteL3HatM_pos hs
  have hnum : 0 < finiteL3HatM r s * (r - finiteL3HatM r s + 1) := by nlinarith
  exact div_pos (by exact_mod_cast hnum) (by positivity)

theorem finiteL3UpperGamma_pos {r s : ℕ} (hs : 1 ≤ s) (hsr : s < r) :
    0 < finiteL3UpperGamma r s := by
  rw [finiteL3UpperGamma_def]
  exact div_pos (by exact_mod_cast Nat.mul_pos (by omega : 0 < r) (by omega : 0 < s))
    (by positivity)

/-- Upper bound of Lemma `\label{lemma-L3}`: for $1 \le s < r \le \rho$,
$T \lesssim p^{-r s / (s + 1)}$ for `finiteLZeroSet r s s`. -/
theorem stochLe_crossOriginHitTime_finiteLZeroSet_symm {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s s) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-finiteL3UpperGamma r s)) := by
  have hγ : 0 < finiteL3UpperGamma r s := finiteL3UpperGamma_pos hs hsr
  refine stochLe_crossOriginHitTime_of_finiteLSpan_linear (isLowerSet_finiteLZeroSet r s s)
    (C := 3) (by omega) hγ fun n hno ↦ ?_
  have hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop :=
    tendsto_natCast_atTop_of_rpow_isLittleO hγ hno
  have hmul_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ) ^ finiteL3UpperGamma r s)
      smallProbFilter atTop :=
    tendsto_mul_rpow_atTop_of_rpow_isLittleO (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hno
  have hstrip_top : Tendsto (fun p : unitInterval ↦
      (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s *
        (min ((n p : ℝ) * (p : ℝ) ^ s) 1) ^ (r - s)) smallProbFilter atTop := by
    have hpow_top : Tendsto (fun p : unitInterval ↦
        ((n p : ℝ) * (p : ℝ) ^ finiteL3UpperGamma r s) ^ (s + 1)) smallProbFilter atTop :=
      (tendsto_pow_atTop (by omega : s + 1 ≠ 0)).comp hmul_top
    have hmin_top : Tendsto (fun p : unitInterval ↦
        min (n p : ℝ) (((n p : ℝ) * (p : ℝ) ^ finiteL3UpperGamma r s) ^ (s + 1)))
        smallProbFilter atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        ((hn_top.eventually_ge_atTop b).and (hpow_top.eventually_ge_atTop b)).mono fun _ h ↦
          le_min h.1 h.2
    refine tendsto_atTop_mono' smallProbFilter ?_ hmin_top
    filter_upwards [eventually_pos_smallProbFilter,
      hmul_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with p hp hge1
    have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hexp : (s : ℝ) ≤ finiteL3UpperGamma r s := by
      rw [finiteL3UpperGamma_def, le_div_iff₀ (by positivity)]
      exact_mod_cast (by nlinarith : s * (s + 1) ≤ r * s)
    have hps : (p : ℝ) ^ finiteL3UpperGamma r s ≤ (p : ℝ) ^ s := by
      rw [← Real.rpow_natCast (p : ℝ) s]
      exact Real.rpow_le_rpow_of_exponent_ge hp hp1 hexp
    have hnps : 1 ≤ (n p : ℝ) * (p : ℝ) ^ s :=
      hge1.trans (mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg _))
    rw [min_eq_right hnps, one_pow, mul_one]
    rcases le_total ((n p : ℝ) * (p : ℝ) ^ r) 1 with hle | hge
    · rw [min_eq_left hle]
      refine (min_le_right _ _).trans_eq ?_
      have hpr : ((p : ℝ) ^ finiteL3UpperGamma r s) ^ (s + 1) = ((p : ℝ) ^ r) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_natCast _ s, ← Real.rpow_mul hp.le, finiteL3UpperGamma_def]
        congr 1; push_cast; field_simp
      calc ((n p : ℝ) * (p : ℝ) ^ finiteL3UpperGamma r s) ^ (s + 1)
          = (n p : ℝ) ^ (s + 1) * ((p : ℝ) ^ finiteL3UpperGamma r s) ^ (s + 1) := mul_pow _ _ _
        _ = (n p : ℝ) ^ (s + 1) * ((p : ℝ) ^ r) ^ s := by rw [hpr]
        _ = (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) ^ s := by rw [pow_succ', mul_pow]; ring
    · rw [min_eq_right hge, one_pow, mul_one]; exact min_le_left _ _
  exact withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip hs hsr.le hsr.le hrρ hn_top hstrip_top

/-- Upper power of Lemma `\label{lemma-L3}`: for $1 \le s < r \le \rho$,
`finiteL3UpperGamma r s` is an upper power of `finiteLZeroSet r s s`. -/
theorem isUpperPower_finiteLZeroSet_symm {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ) :
    IsUpperPower (finiteLZeroSet r s s) ρ (finiteL3UpperGamma r s) :=
  isUpperPower_of_stochLe (finiteL3UpperGamma_pos hs hsr)
    (stochLe_crossOriginHitTime_finiteLZeroSet_symm hs hsr hrρ)

/-- Greedy single-element cluster partition on a finite set `Y ⊆ ℤ` with respect to `torusDist`
under `g : ℤ → ℤ` and threshold `D`. -/
private lemma finset_partition_clusters {n D : ℕ} (hn : 1 ≤ n) (g : ℤ → ℤ) :
    ∀ Y : Finset ℤ, ∃ parts : Finset (Finset ℤ),
      (∀ C ∈ parts, C.Nonempty ∧ C ⊆ Y ∧
        ∃ yc ∈ C, ∀ u ∈ C, torusDist n (g u) (g yc) ≤ (#C - 1) * D) ∧
      (parts : Set (Finset ℤ)).PairwiseDisjoint id ∧
      parts.biUnion id = Y ∧
      (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ →
        ∀ u ∈ C₁, ∀ v ∈ C₂, D < torusDist n (g u) (g v)) := by
  classical
  intro Y
  induction hcard : #Y using Nat.strong_induction_on generalizing Y with
  | _ N ih =>
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · -- Grow a single cluster `C ⊆ Y` starting from `{y₀}` one nearby element at a time.
      have hgrow : ∀ k, ∀ C : Finset ℤ, C ⊆ Y → #C ≤ #Y → y₀ ∈ C →
          (∀ u ∈ C, torusDist n (g u) (g y₀) ≤ (#C - 1) * D) → #Y - #C ≤ k →
          ∃ C' : Finset ℤ, C ⊆ C' ∧ C' ⊆ Y ∧ y₀ ∈ C' ∧
            (∀ u ∈ C', torusDist n (g u) (g y₀) ≤ (#C' - 1) * D) ∧
            ∀ u ∈ C', ∀ v ∈ Y \ C', D < torusDist n (g u) (g v) := by
        intro k
        induction k with
        | zero =>
          intro C hCY _ hy0 hdist hrem
          have hYC : Y \ C = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            have := Finset.card_sdiff_add_card_inter Y C
            rw [Finset.inter_eq_right.mpr hCY] at this
            exact Finset.eq_of_subset_of_card_le hCY (by omega) ▸ Finset.Subset.rfl
          exact ⟨C, Finset.Subset.rfl, hCY, hy0, hdist, fun _ _ v hv ↦ by simp [hYC] at hv⟩
        | succ k ihk =>
          intro C hCY hCle hy0 hdist hrem
          by_cases hex : ∃ v ∈ Y \ C, ∃ u ∈ C, torusDist n (g u) (g v) ≤ D
          · rcases hex with ⟨v, hv, u, hu, huv⟩
            have hvY : v ∈ Y := (Finset.mem_sdiff.mp hv).1
            have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
            have hC1sub : insert v C ⊆ Y := Finset.insert_subset hvY hCY
            have hC1card : #(insert v C) = #C + 1 := Finset.card_insert_of_notMem hvC
            have hCpos : 1 ≤ #C := Finset.card_pos.mpr ⟨y₀, hy0⟩
            have hdist1 : ∀ w ∈ insert v C,
                torusDist n (g w) (g y₀) ≤ (#(insert v C) - 1) * D := by
              intro w hw
              rw [hC1card]
              rcases Finset.mem_insert.mp hw with rfl | hwC
              · have hvu : torusDist n (g w) (g u) ≤ D := by rw [torusDist_comm]; exact huv
                have h1 := (torusDist_triangle hn (g w) (g u) (g y₀)).trans
                  (Nat.add_le_add hvu (hdist u hu))
                have : D + (#C - 1) * D = #C * D := by
                  cases hc : #C with
                  | zero => omega
                  | succ m => simp [Nat.succ_mul, add_comm]
                rw [Nat.add_sub_cancel]
                omega
              · exact (hdist w hwC).trans (Nat.mul_le_mul_right D (by omega))
            obtain ⟨C', h1, h2, h3, h4, h5⟩ := ihk (insert v C) hC1sub
              (Finset.card_le_card hC1sub) (Finset.mem_insert_of_mem hy0) hdist1 (by omega)
            exact ⟨C', (Finset.subset_insert v C).trans h1, h2, h3, h4, h5⟩
          · push Not at hex
            exact ⟨C, Finset.Subset.rfl, hCY, hy0, hdist, fun u hu v hv ↦ hex v hv u hu⟩
      obtain ⟨C, _, hCY, hy0C, hCdist, hCsep⟩ := hgrow #Y {y₀}
        (Finset.singleton_subset_iff.mpr hy₀)
        (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨y₀, hy₀⟩)
        (Finset.mem_singleton_self y₀) (by intro u hu; simp [Finset.mem_singleton.mp hu]) (by omega)
      have hCne : C.Nonempty := ⟨y₀, hy0C⟩
      have hrem_lt : #(Y \ C) < N := by
        have h1 := Finset.card_sdiff_add_card_inter Y C
        rw [Finset.inter_eq_right.mpr hCY] at h1
        have := Finset.card_pos.mpr hCne; omega
      obtain ⟨parts', hp'_prop, hp'_disj, hp'_un, hp'_sep⟩ := ih #(Y \ C) hrem_lt (Y \ C) rfl
      have hCnot : C ∉ parts' := fun h ↦ by
        have hsub : C ⊆ Y \ C := (hp'_prop C h).2.1
        exact (Finset.mem_sdiff.mp (hsub hy0C)).2 hy0C
      refine ⟨insert C parts', ?_, ?_, ?_, ?_⟩
      · intro D' hD'
        rcases Finset.mem_insert.mp hD' with rfl | hD'p
        · exact ⟨hCne, hCY, y₀, hy0C, hCdist⟩
        · obtain ⟨hne, hsub, yc, hyc, hd⟩ := hp'_prop D' hD'p
          exact ⟨hne, hsub.trans Finset.sdiff_subset, yc, hyc, hd⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hC₁) with rfl | h1 <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hC₂) with rfl | h2
        · exact absurd rfl hne
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦
            (Finset.mem_sdiff.mp ((hp'_prop C₂ h2).2.1 hz2)).2 hz1
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦
            (Finset.mem_sdiff.mp ((hp'_prop C₁ h1).2.1 hz1)).2 hz2
        · exact hp'_disj h1 h2 hne
      · rw [Finset.biUnion_insert, hp'_un]
        exact Finset.union_sdiff_of_subset hCY
      · intro C₁ hC₁ C₂ hC₂ hne u hu v hv
        rcases Finset.mem_insert.mp hC₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hC₂ with rfl | h2
        · exact absurd rfl hne
        · exact hCsep u hu v ((hp'_prop C₂ h2).2.1 hv)
        · rw [torusDist_comm]; exact hCsep v hv u ((hp'_prop C₁ h1).2.1 hu)
        · exact hp'_sep C₁ h1 C₂ h2 hne u hu v hv

/-- Horizontal $m$-cluster witness event for Lemma `\label{lemma-L3}`. -/
private def l3BadHoriz (r m n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  let W := 7 * r * M
  let J := Finset.Ico (0 : ℤ) n
  ∃ k : Fin m, ∃ a : Fin (k.1 + 1) → ℕ,
    (∀ i, 1 ≤ a i ∧ a i ≤ m) ∧ (∑ i, a i = m) ∧
    ∃ y₀ ∈ J, ∃ x : Fin (k.1 + 1) → ℤ, (∀ i, x i ∈ J) ∧
    ∃ K : Fin (k.1 + 1) → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ torusBox n (x i) y₀ W ∧ #(K i) = a i * (r - m + 1) ∧
        (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)

/-- Deterministic slow-saturation trigger for Lemma `\label{lemma-L3}`: at the first step `τ`
creating $m$ horizontal saturated lines inside some `3 * r * M`-interval, `ξ₀` satisfies
`l3BadHoriz r m n M ξ₀`. -/
private theorem l3_horiz_cluster_implies_bad {r s m ρ n M τ : ℕ}
    (hm1 : 1 ≤ m) (h2ms : 2 * m ≤ s) (hsr : s < r) (hn : 1 ≤ n) (hM : 2 * r * ρ + 1 ≤ M)
    {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState} (hf : IsValidSlowSatRun r s ρ n M ξ₀ f)
    (hnoH : ∀ y₀ ∈ Finset.Ico (0 : ℤ) n,
      #((f τ).horizH ∩ torusInterval n y₀ (3 * r * M)) < m)
    (hnoV : ∀ x₀ ∈ Finset.Ico (0 : ℤ) n,
      #((f τ).vertV ∩ torusInterval n x₀ (3 * r * M)) < m)
    {yStar : ℤ} (hyStarI : yStar ∈ Finset.Ico (0 : ℤ) n) (hyStarH : yStar ∉ (f τ).horizH)
    (hyStarSat : IsHorizMSat r n M ((f τ).eff n) yStar)
    {y₀ : ℤ}
    (hm_ge : m ≤ #(insert yStar (f τ).horizH ∩ torusInterval n y₀ (3 * r * M))) :
    l3BadHoriz r m n M ξ₀ := by
  classical
  set R : ℕ := (r - 1) * ρ
  set W : ℕ := 7 * r * M
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have hRM : 2 * R + 1 ≤ M := by
    have : R ≤ r * ρ := Nat.mul_le_mul_right ρ (by omega)
    nlinarith
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hm_ge
  -- For each `y ∈ Y`, pick its entry time `t_y ≤ τ` and saturation witness `(x_y, X_y)`.
  have hYsat : ∀ y ∈ Y, ∃ t ≤ τ, y ∉ (f t).horizH ∧
      ∃ xy ∈ Finset.Ico (0 : ℤ) n, ∃ X : Finset ℤ,
        X ⊆ torusInterval n xy M ∧ #X = r ∧ ∀ x ∈ X, (x, y) ∈ (f t).eff n := by
    intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp (hYsub hy)).1 with rfl | hyH
    · obtain ⟨xy, hxy, X, hXs, hXc, hXm⟩ := exists_horizMSat_finset hyStarSat
      exact ⟨τ, le_rfl, hyStarH, xy, hxy, X, hXs, hXc, hXm⟩
    · obtain ⟨t, htlt, hynot, hysat, _⟩ := hf.exists_horizH_entry hyH
      obtain ⟨xy, hxy, X, hXs, hXc, hXm⟩ := exists_horizMSat_finset hysat
      exact ⟨t, htlt.le, hynot, xy, hxy, X, hXs, hXc, hXm⟩
  let ty : ℤ → ℕ := fun y ↦ if h : y ∈ Y then Classical.choose (hYsat y h) else 0
  let xbase : ℤ → ℤ := fun y ↦
    if h : y ∈ Y then Classical.choose (Classical.choose_spec (hYsat y h)).2.2 else 0
  let Xset : ℤ → Finset ℤ := fun y ↦
    if h : y ∈ Y then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hYsat y h)).2.2).2
    else ∅
  have hYprop : ∀ y ∈ Y, ty y ≤ τ ∧ y ∉ (f (ty y)).horizH ∧
      xbase y ∈ Finset.Ico (0 : ℤ) n ∧ Xset y ⊆ torusInterval n (xbase y) M ∧
      #(Xset y) = r ∧ ∀ x ∈ Xset y, (x, y) ∈ (f (ty y)).eff n := by
    intro y hy
    have h1 := Classical.choose_spec (hYsat y hy)
    have h2 := Classical.choose_spec h1.2.2
    have h3 := Classical.choose_spec h2.2
    simp only [ty, xbase, Xset, dite_eq_left hy]
    exact ⟨h1.1, h1.2.1, h2.1, h3.1, h3.2.1, h3.2.2⟩
  -- Partition `Y` into clusters at horizontal base threshold `3 * M`.
  obtain ⟨parts, hparts_prop, hparts_disj, hparts_un, hparts_sep⟩ :=
    finset_partition_clusters (D := 3 * M) hn xbase Y
  have hparts_sum : ∑ C ∈ parts, #C = m := by
    calc ∑ C ∈ parts, #C = ∑ C ∈ parts, #(id C) := rfl
      _ = #(parts.biUnion id) := (Finset.card_biUnion hparts_disj).symm
      _ = m := by rw [hparts_un, hYcard]
  have hparts_pos : 1 ≤ #parts := by
    by_contra h0
    have hemp : parts = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hparts_sum; omega
  have hparts_le : #parts ≤ m := by
    calc #parts = ∑ _C ∈ parts, 1 := by simp
      _ ≤ ∑ C ∈ parts, #C := Finset.sum_le_sum fun C hC ↦ Finset.card_pos.mpr (hparts_prop C hC).1
      _ = m := hparts_sum
  -- Vertical base `b₀ = (y₀ - M) % n` covers every `b` within distance `R` of `Y`.
  let b₀ : ℤ := (y₀ - (M : ℤ)) % (n : ℤ)
  have hb₀I : b₀ ∈ Finset.Ico (0 : ℤ) n :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
  have hy_in_b₀ : ∀ y ∈ Y, ∀ z : ℤ, 0 ≤ z → z < (n : ℤ) → torusDist n z y ≤ R →
      z ∈ torusInterval n b₀ W := by
    intro y hy z hz0 hzn hdz
    have hyI : y ∈ torusInterval n y₀ (3 * r * M) := (Finset.mem_inter.mp (hYsub hy)).2
    rcases mem_torusInterval.mp hyI with ⟨j, hj, rfl⟩
    have hdz' : torusDist n ((y₀ + (j : ℤ)) % (n : ℤ)) z ≤ R := by rw [torusDist_comm]; exact hdz
    have hz1 := mem_torusInterval_of_torusDist_le hn hdz'
    rw [Int.emod_eq_of_lt hz0 hzn] at hz1
    rcases mem_torusInterval.mp hz1 with ⟨t, ht, hteq⟩
    rw [mem_torusInterval]
    refine ⟨j + t + (M - R), ?_, ?_⟩
    · dsimp only [W]; have : M - R ≤ M := Nat.sub_le M R; nlinarith
    rw [← hteq]
    have hMR : ((M - R : ℕ) : ℤ) = (M : ℤ) - (R : ℤ) := by omega
    calc (b₀ + ((j + t + (M - R) : ℕ) : ℤ)) % (n : ℤ)
        = (((y₀ - (M : ℤ)) % (n : ℤ)) + ((j : ℤ) + (t : ℤ) + ((M : ℤ) - (R : ℤ)))) % (n : ℤ) := by
          push_cast; rw [hMR]
      _ = ((y₀ - (M : ℤ)) + ((j : ℤ) + (t : ℤ) + ((M : ℤ) - (R : ℤ)))) % (n : ℤ) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      _ = (((y₀ + (j : ℤ)) - (R : ℤ)) + (t : ℤ)) % (n : ℤ) := by ring_nf
      _ = (((y₀ + (j : ℤ)) % (n : ℤ) - (R : ℤ)) + (t : ℤ)) % (n : ℤ) := by
          simp [Int.add_emod, Int.sub_emod]
  -- Each cluster `C ∈ parts` produces an x-anchor `aC` and a black subset `KC` of size
  -- `#C * (r - m + 1)` whose first coordinates lie inside `U_C := C.biUnion Xset`.
  have hcluster : ∀ C ∈ parts, ∃ aC ∈ Finset.Ico (0 : ℤ) n, ∃ KC : Finset (ℤ × ℤ),
      KC ⊆ torusBox n aC b₀ W ∧ #KC = #C * (r - m + 1) ∧
      KC ⊆ (f 0).occA ∧ ∀ b ∈ KC, b.1 ∈ C.biUnion Xset := by
    intro C hC
    obtain ⟨_, hCY, yc, hycC, hCdist⟩ := hparts_prop C hC
    have hC_le : #C ≤ m := by rw [← hYcard]; exact Finset.card_le_card hCY
    let d : ℕ := (3 * m - 2) * M
    let aC : ℤ := (xbase yc - (d : ℤ)) % (n : ℤ)
    have haCI : aC ∈ Finset.Ico (0 : ℤ) n :=
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
    let U : Finset ℤ := C.biUnion Xset
    have hU_sub : U ⊆ torusInterval n aC (3 * r * M) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨y, hyC, hxX⟩
      have hyY := hCY hyC
      have hxI := torusInterval_subset_Ico hn (xbase y) M ((hYprop y hyY).2.2.2.1 hxX)
      have hx0 : 0 ≤ x := (Finset.mem_Ico.mp hxI).1
      have hxn : x < (n : ℤ) := (Finset.mem_Ico.mp hxI).2
      have hxb_mem : xbase y ∈ torusInterval n (xbase y) M := by
        rw [mem_torusInterval]
        have hxbI := Finset.mem_Ico.mp (hYprop y hyY).2.2.1
        exact ⟨0, by omega, by simpa using Int.emod_eq_of_lt hxbI.1 hxbI.2⟩
      have hdx1 : torusDist n x (xbase y) ≤ M :=
        torusDist_le_of_mem_torusInterval_pair hn ((hYprop y hyY).2.2.2.1 hxX) hxb_mem
      have hdx2 : torusDist n (xbase y) (xbase yc) ≤ (m - 1) * (3 * M) :=
        (hCdist y hyC).trans (Nat.mul_le_mul_right _ (by omega))
      have hdxc : torusDist n (xbase yc) x ≤ d := by
        rw [torusDist_comm]
        have htri := (torusDist_triangle hn x (xbase y) (xbase yc)).trans (Nat.add_le_add hdx1 hdx2)
        have hd_eq : M + (m - 1) * (3 * M) = d := by
          dsimp only [d]; cases hm : m with
          | zero => omega
          | succ m' =>
            rw [Nat.add_sub_cancel, show 3 * (m' + 1) - 2 = 3 * m' + 1 by omega]
            ring
        omega
      have h1 := mem_torusInterval_of_torusDist_le hn hdxc
      rw [Int.emod_eq_of_lt hx0 hxn] at h1
      rw [show aC = (xbase yc - (d : ℤ)) % (n : ℤ) from rfl, torusInterval_emod_start]
      have h2d : 2 * d + 1 ≤ 3 * r * M := by
        dsimp only [d]
        have h6m : 2 * (3 * m - 2) ≤ 3 * r - 1 := by omega
        have : 2 * ((3 * m - 2) * M) = (2 * (3 * m - 2)) * M := by ring
        have hmul : (2 * (3 * m - 2)) * M ≤ (3 * r - 1) * M := Nat.mul_le_mul_right M h6m
        have h3r : (3 * r - 1) * M + M = 3 * r * M := by
          cases hr3 : 3 * r with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        omega
      exact torusInterval_mono_len n _ h2d h1
    have hUV_lt : #(U ∩ (f τ).vertV) < m := by
      have hsub : U ∩ (f τ).vertV ⊆ (f τ).vertV ∩ torusInterval n aC (3 * r * M) := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hU_sub (Finset.mem_inter.mp hx).1⟩
      exact (Finset.card_le_card hsub).trans_lt (hnoV aC haCI)
    let U' := U \ (f τ).vertV
    let Box := ((f 0).occA ∩ torusBox n aC b₀ W).filter fun b ↦ b.1 ∈ U
    have hcol : ∀ x ∈ U', #(C.filter fun y ↦ x ∈ Xset y) ≤ #(Box.filter fun b ↦ b.1 = x) := by
      intro x hxU'
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hxU').1
      have hxV : x ∉ (f τ).vertV := (Finset.mem_sdiff.mp hxU').2
      let Yx := C.filter fun y ↦ x ∈ Xset y
      by_cases hall : ∀ y ∈ Yx, (x, y) ∈ (f 0).occA
      · let img := Yx.image fun y ↦ (x, y)
        have himg_sub : img ⊆ Box.filter fun b ↦ b.1 = x := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
          have hyY : y ∈ Y := hCY hyC
          have hyI := Finset.mem_Ico.mp
            (torusInterval_subset_Ico hn y₀ (3 * r * M) (Finset.mem_inter.mp (hYsub hyY)).2)
          have h37 : 3 * r * M ≤ W := Nat.mul_le_mul_right M (by omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
            ⟨hall y hy, mem_torusBox.mpr ⟨torusInterval_mono_len n aC h37 (hU_sub hxU),
              hy_in_b₀ y hyY y hyI.1 hyI.2 (by simp)⟩⟩, hxU⟩, rfl⟩
        have hcard : #img = #Yx := Finset.card_image_of_injective Yx fun _ _ h ↦ (Prod.mk.inj h).2
        exact hcard ▸ Finset.card_le_card himg_sub
      · push Not at hall
        rcases hall with ⟨y, hyYx, hnot0⟩
        have hyC : y ∈ C := (Finset.mem_filter.mp hyYx).1
        have hxXy : x ∈ Xset y := (Finset.mem_filter.mp hyYx).2
        have hyY : y ∈ Y := hCY hyC
        obtain ⟨hty, hynot, _, _, _, hXmem⟩ := hYprop y hyY
        have hocc : (x, y) ∈ (f (ty y)).occA := by
          rcases mem_slowSatState_eff.mp (hXmem x hxXy) with hA | ⟨_, hH | hV⟩
          · exact hA
          · exact absurd hH hynot
          · exact absurd (hf.vertV_mono hty hV) hxV
        obtain ⟨t_z, ht_z_lt, _, _, L, hLsub, hLcard, hLprop⟩ :=
          exists_black_vert_card_of_mem_slowSatA (by omega : 1 ≤ s) (by omega) hn hM hf hocc hnot0
        have hHnear_lt : #((f t_z).horizH.filter fun y' ↦ torusDist n y' y ≤ r * ρ) < m := by
          let yS : ℤ := (y - (r * ρ : ℕ) : ℤ) % (n : ℤ)
          have hySI : yS ∈ Finset.Ico (0 : ℤ) n :=
            Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
          have hsub : ((f t_z).horizH.filter fun y' ↦ torusDist n y' y ≤ r * ρ) ⊆
              (f τ).horizH ∩ torusInterval n yS (3 * r * M) := by
            intro y' hy'
            obtain ⟨hy'H, hd⟩ := Finset.mem_filter.mp hy'
            have hy'τ : y' ∈ (f τ).horizH := hf.horizH_mono (by omega : t_z ≤ τ) hy'H
            have hy'I := Finset.mem_Ico.mp ((((isValidSlowSatRun_def ..).mp hf).2.1 τ).2.1 hy'τ)
            have hd' : torusDist n y y' ≤ r * ρ := by rw [torusDist_comm]; exact hd
            have h1 := mem_torusInterval_of_torusDist_le hn hd'
            rw [Int.emod_eq_of_lt hy'I.1 hy'I.2] at h1
            refine Finset.mem_inter.mpr ⟨hy'τ, ?_⟩
            rw [show yS = (y - (r * ρ : ℕ) : ℤ) % (n : ℤ) from rfl, torusInterval_emod_start]
            exact torusInterval_mono_len n _ (by nlinarith : 2 * (r * ρ) + 1 ≤ 3 * r * M) h1
          exact (Finset.card_le_card hsub).trans_lt (hnoH yS hySI)
        have hLB : L ⊆ Box.filter fun b ↦ b.1 = x := by
          intro b hb
          have hb0 : b ∈ (f 0).occA := hLsub hb
          have hbI := mem_latticeBox2D.mp ((((isValidSlowSatRun_def ..).mp hf).2.1 0).1 hb0)
          obtain ⟨hb1, _, hbd⟩ := hLprop b hb
          dsimp only at hb1 hbd
          have h37 : 3 * r * M ≤ W := Nat.mul_le_mul_right M (by omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
            ⟨hb0, mem_torusBox.mpr ⟨by rw [hb1]; exact torusInterval_mono_len n aC h37 (hU_sub hxU),
              hy_in_b₀ y hyY b.2 hbI.2.1 hbI.2.2 hbd⟩⟩, hb1 ▸ hxU⟩, hb1⟩
        have hYx_le : #Yx ≤ #C := Finset.card_filter_le _ _
        have hL_le : #L ≤ #(Box.filter fun b ↦ b.1 = x) := Finset.card_le_card hLB
        dsimp only [Yx] at hYx_le
        dsimp only at hLcard
        omega
    have hBox_ge : #C * (r - m + 1) ≤ #Box := by
      have hdisj : (U' : Set ℤ).PairwiseDisjoint fun x ↦ Box.filter fun b ↦ b.1 = x :=
        fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
          hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
      have hbi_sub : U'.biUnion (fun x ↦ Box.filter fun b ↦ b.1 = x) ⊆ Box := by
        intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨_, _, hbf⟩
        exact (Finset.mem_filter.mp hbf).1
      have hdbl : ∑ x ∈ U', #(C.filter fun y ↦ x ∈ Xset y) =
          ∑ y ∈ C, #(Xset y \ (f τ).vertV) := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, U', U, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨_, hxV⟩, hxX⟩ ↦ ⟨hxX, hxV⟩, fun ⟨hxX, hxV⟩ ↦ ⟨⟨⟨y, hy, hxX⟩, hxV⟩, hxX⟩⟩
      have hrow : ∀ y ∈ C, r - m + 1 ≤ #(Xset y \ (f τ).vertV) := by
        intro y hy
        have hsub : Xset y ∩ (f τ).vertV ⊆ U ∩ (f τ).vertV :=
          Finset.inter_subset_inter_right (Finset.subset_biUnion_of_mem Xset hy)
        have h1 := Finset.card_sdiff_add_card_inter (Xset y) (f τ).vertV
        have h2 := Finset.card_le_card hsub
        have h3 := (hYprop y (hCY hy)).2.2.2.2.1
        omega
      calc #C * (r - m + 1)
          = ∑ _y ∈ C, (r - m + 1) := by simp
        _ ≤ ∑ y ∈ C, #(Xset y \ (f τ).vertV) := Finset.sum_le_sum hrow
        _ = ∑ x ∈ U', #(C.filter fun y ↦ x ∈ Xset y) := hdbl.symm
        _ ≤ ∑ x ∈ U', #(Box.filter fun b ↦ b.1 = x) := Finset.sum_le_sum hcol
        _ = #(U'.biUnion fun x ↦ Box.filter fun b ↦ b.1 = x) := (Finset.card_biUnion hdisj).symm
        _ ≤ #Box := Finset.card_le_card hbi_sub
    obtain ⟨KC, hKCsub, hKCcard⟩ := Finset.exists_subset_card_eq hBox_ge
    refine ⟨aC, haCI, KC, fun b hb ↦ (Finset.mem_inter.mp (Finset.mem_filter.mp (hKCsub hb)).1).2,
      hKCcard, fun b hb ↦ (Finset.mem_inter.mp (Finset.mem_filter.mp (hKCsub hb)).1).1,
      fun b hb ↦ (Finset.mem_filter.mp (hKCsub hb)).2⟩
  -- Assemble the `l3BadHoriz` witness indexed by `Fin (#parts)`.
  have hA0_sub : ∀ K : Finset (ℤ × ℤ), K ⊆ (f 0).occA → (K : Set (ℤ × ℤ)) ⊆ ξ₀ := fun K hK z hz ↦
    (mem_slowSatInit_occA.mp
      (by rw [← ((isValidSlowSatRun_def ..).mp hf).1]; exact hK (Finset.mem_coe.mp hz))).2
  let k : Fin m := ⟨#parts - 1, by omega⟩
  have hk_eq : k.1 + 1 = #parts := by dsimp only [k]; omega
  let e : Fin (k.1 + 1) ≃ {C // C ∈ parts} :=
    (finCongr hk_eq).trans parts.equivFin.symm
  let Cfun : Fin (k.1 + 1) → Finset ℤ := fun i ↦ (e i).1
  have hCmem : ∀ i, Cfun i ∈ parts := fun i ↦ (e i).2
  refine ⟨k, fun i ↦ #(Cfun i), fun i ↦ ⟨Finset.card_pos.mpr (hparts_prop _ (hCmem i)).1,
      (Finset.card_le_card (hparts_prop _ (hCmem i)).2.1).trans_eq hYcard⟩, ?_,
    b₀, hb₀I, fun i ↦ Classical.choose (hcluster (Cfun i) (hCmem i)),
    fun i ↦ (Classical.choose_spec (hcluster (Cfun i) (hCmem i))).1,
    fun i ↦ Classical.choose (Classical.choose_spec (hcluster (Cfun i) (hCmem i))).2, ?_, ?_⟩
  · calc ∑ i : Fin (k.1 + 1), #(Cfun i)
        = ∑ C : {C // C ∈ parts}, #C.1 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ C ∈ parts, #C := Finset.sum_coe_sort parts _
      _ = m := hparts_sum
  · intro i
    have hs := Classical.choose_spec (Classical.choose_spec (hcluster (Cfun i) (hCmem i))).2
    exact ⟨hs.1, hs.2.1, hA0_sub _ hs.2.2.1⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun b hbi hbj ↦ ?_
    have h1 := (Classical.choose_spec
      (Classical.choose_spec (hcluster (Cfun i) (hCmem i))).2).2.2.2 b hbi
    have h2 := (Classical.choose_spec
      (Classical.choose_spec (hcluster (Cfun j) (hCmem j))).2).2.2.2 b hbj
    rcases Finset.mem_biUnion.mp h1 with ⟨y₁, hy₁C, hb₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨y₂, hy₂C, hb₂⟩
    have hCne : Cfun i ≠ Cfun j := fun heq ↦ hij (e.injective (Subtype.ext heq))
    have hsep := hparts_sep _ (hCmem i) _ (hCmem j) hCne y₁ hy₁C y₂ hy₂C
    have hy₁Y := (hparts_prop _ (hCmem i)).2.1 hy₁C
    have hy₂Y := (hparts_prop _ (hCmem j)).2.1 hy₂C
    have hxb1 : xbase y₁ ∈ torusInterval n (xbase y₁) M := by
      rw [mem_torusInterval]
      have hI := Finset.mem_Ico.mp (hYprop y₁ hy₁Y).2.2.1
      exact ⟨0, by omega, by simpa using Int.emod_eq_of_lt hI.1 hI.2⟩
    have hxb2 : xbase y₂ ∈ torusInterval n (xbase y₂) M := by
      rw [mem_torusInterval]
      have hI := Finset.mem_Ico.mp (hYprop y₂ hy₂Y).2.2.1
      exact ⟨0, by omega, by simpa using Int.emod_eq_of_lt hI.1 hI.2⟩
    have hd1 : torusDist n (xbase y₁) b.1 ≤ M :=
      torusDist_le_of_mem_torusInterval_pair hn hxb1 ((hYprop y₁ hy₁Y).2.2.2.1 hb₁)
    have hd2 : torusDist n b.1 (xbase y₂) ≤ M :=
      torusDist_le_of_mem_torusInterval_pair hn ((hYprop y₂ hy₂Y).2.2.2.1 hb₂) hxb2
    have htri := (torusDist_triangle hn (xbase y₁) b.1 (xbase y₂)).trans (Nat.add_le_add hd1 hd2)
    omega

/-- Measurability of `l3BadHoriz`. -/
private theorem measurableSet_l3BadHoriz (r m n M : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | l3BadHoriz r m n M ξ₀} := by
  classical
  let J := Finset.Ico (0 : ℤ) n
  let Comp (k : Fin m) : Finset (Fin (k.1 + 1) → ℕ) :=
    (Fintype.piFinset fun _ ↦ Finset.Icc 1 m).filter fun a ↦ ∑ i, a i = m
  let Xdom (k : Fin m) : Finset (Fin (k.1 + 1) → ℤ) := Fintype.piFinset fun _ ↦ J
  have heq : {ξ₀ : Set (ℤ × ℤ) | l3BadHoriz r m n M ξ₀} =
      ⋃ k : Fin m, ⋃ a ∈ Comp k, ⋃ y₀ ∈ J, ⋃ x ∈ Xdom k,
        {ξ₀ : Set (ℤ × ℤ) | ∃ K : Fin (k.1 + 1) → Finset (ℤ × ℤ),
          (∀ i, K i ⊆ torusBox n (x i) y₀ (7 * r * M) ∧ #(K i) = a i * (r - m + 1) ∧
            (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧ Pairwise fun i j ↦ Disjoint (K i) (K j)} := by
    ext ξ₀
    simp only [l3BadHoriz, Comp, Xdom, J, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨k, a, ha, hsum, y₀, hy₀, x, hx, K, hK, hD⟩
      exact ⟨k, a, ⟨ha, hsum⟩, y₀, hy₀, x, hx, K, hK, hD⟩
    · rintro ⟨k, a, ⟨ha, hsum⟩, y₀, hy₀, x, hx, K, hK, hD⟩
      exact ⟨k, a, ha, hsum, y₀, hy₀, x, hx, K, hK, hD⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    MeasurableSet.biUnion (Finset.countable_toSet (Comp k)) fun a _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet J) fun y₀ _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet (Xdom k)) fun x _ ↦
    measurableSet_exists_disjoint_card_subsets
      (fun i ↦ torusBox n (x i) y₀ (7 * r * M)) (fun i ↦ a i * (r - m + 1))

/-- Probability bound for `l3BadHoriz`. -/
private theorem l3BadHoriz_prob_le {r m n M : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l3BadHoriz r m n M ξ₀} ≤
      ((m * m ^ m : ℕ) : ℝ) * ((7 * r * M : ℕ) : ℝ) ^ (2 * m * r) *
        (n : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1)) := by
  classical
  set W : ℕ := 7 * r * M
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by dsimp only [W]; exact_mod_cast (by nlinarith : 1 ≤ 7 * r * M)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let J := Finset.Ico (0 : ℤ) n
  have hJcard : (#J : ℝ) = (n : ℝ) := by simp [J]
  let Comp (k : Fin m) : Finset (Fin (k.1 + 1) → ℕ) :=
    (Fintype.piFinset fun _ ↦ Finset.Icc 1 m).filter fun a ↦ ∑ i, a i = m
  let Xdom (k : Fin m) : Finset (Fin (k.1 + 1) → ℤ) := Fintype.piFinset fun _ ↦ J
  let Ev (k : Fin m) (a : Fin (k.1 + 1) → ℕ) : Set (Set (ℤ × ℤ)) :=
    {ξ₀ | ∃ yx ∈ J ×ˢ Xdom k, ∃ K : Fin (k.1 + 1) → Finset (ℤ × ℤ),
      (∀ i, K i ⊆ torusBox n (yx.2 i) yx.1 W ∧ #(K i) = a i * (r - m + 1) ∧
        (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧ Pairwise fun i j ↦ Disjoint (K i) (K j)}
  have hsub : {ξ₀ | l3BadHoriz r m n M ξ₀} ⊆ ⋃ k : Fin m, ⋃ a ∈ Comp k, Ev k a := by
    intro ξ₀ h
    rcases h with ⟨k, a, ha, hsum, y₀, hy₀, x, hx, K, hK, hD⟩
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨a, ?_, (y₀, x), ?_, K, hK, hD⟩⟩
    · simp only [Comp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨ha, hsum⟩
    · exact Finset.mk_mem_product hy₀ (Fintype.mem_piFinset.mpr hx)
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have hEv_le : ∀ (k : Fin m), ∀ a ∈ Comp k,
      μ.real (Ev k a) ≤ (W : ℝ) ^ (2 * m * r) * (n : ℝ) ^ (1 + m) *
        (p : ℝ) ^ (m * (r - m + 1)) := by
    intro k a ha
    have hsum : ∑ i : Fin (k.1 + 1), a i = m := (Finset.mem_filter.mp ha).2
    have hsum_d : ∑ i : Fin (k.1 + 1), a i * (r - m + 1) = m * (r - m + 1) := by
      rw [← Finset.sum_mul, hsum]
    refine (setBernoulli_real_exists_finset_disjoint_le (J ×ˢ Xdom k)
      (fun yx i ↦ torusBox n (yx.2 i) yx.1 W) (fun i ↦ a i * (r - m + 1)) p).trans ?_
    calc ∑ yx ∈ J ×ˢ Xdom k, _
        ≤ ∑ _yx ∈ J ×ˢ Xdom k, (W : ℝ) ^ (2 * m * r) * (p : ℝ) ^ (m * (r - m + 1)) :=
          Finset.sum_le_sum fun yx _ ↦ by
            rw [hsum_d]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg p) _)
            calc ∏ i : Fin (k.1 + 1), (#(torusBox n (yx.2 i) yx.1 W) : ℝ) ^ (a i * (r - m + 1))
                ≤ ∏ i : Fin (k.1 + 1), ((W : ℝ) ^ 2) ^ (a i * (r - m + 1)) := by
                  gcongr with i _
                  exact_mod_cast card_torusBox_le n (yx.2 i) yx.1 W
              _ = (W : ℝ) ^ (2 * (m * (r - m + 1))) := by
                  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_d]
              _ ≤ (W : ℝ) ^ (2 * m * r) :=
                  pow_le_pow_right₀ hW1 (by
                    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * m) (by omega))
      _ = (#(J ×ˢ Xdom k) : ℝ) * ((W : ℝ) ^ (2 * m * r) * (p : ℝ) ^ (m * (r - m + 1))) := by
          simp
      _ ≤ (n : ℝ) ^ (1 + m) * ((W : ℝ) ^ (2 * m * r) * (p : ℝ) ^ (m * (r - m + 1))) := by
          have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (#(J ×ˢ Xdom k) : ℝ) = (n : ℝ) ^ (1 + (k.1 + 1)) := by
            simp [Finset.card_product, Xdom, Fintype.card_piFinset, hJcard, pow_add]
          rw [hcard]
          exact pow_le_pow_right₀ hn1 (by omega)
      _ = (W : ℝ) ^ (2 * m * r) * (n : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1)) := by ring
  calc μ.real {ξ₀ | l3BadHoriz r m n M ξ₀}
      ≤ μ.real (⋃ k : Fin m, ⋃ a ∈ Comp k, Ev k a) := measureReal_mono hsub
    _ ≤ ∑ k : Fin m, μ.real (⋃ a ∈ Comp k, Ev k a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ k : Fin m, ∑ a ∈ Comp k, μ.real (Ev k a) :=
        Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k : Fin m, ∑ _a ∈ Comp k,
          (W : ℝ) ^ (2 * m * r) * (n : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1)) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a ha ↦ hEv_le k a ha
    _ ≤ ∑ _k : Fin m, ((m ^ m : ℕ) : ℝ) *
          ((W : ℝ) ^ (2 * m * r) * (n : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcle : #(Comp k) ≤ m ^ m := by
          calc #(Comp k) ≤ #(Fintype.piFinset fun _ : Fin (k.1 + 1) ↦ Finset.Icc 1 m) :=
                Finset.card_filter_le _ _
            _ = m ^ (k.1 + 1) := by simp [Fintype.card_piFinset]
            _ ≤ m ^ m := Nat.pow_le_pow_right hm1 (by omega)
        exact_mod_cast hcle
    _ = ((m * m ^ m : ℕ) : ℝ) * (W : ℝ) ^ (2 * m * r) *
          (n : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1)) := by
        simp [Nat.cast_mul]; ring

/-- General lower bound for any integer cluster parameter $1 \le m \le s / 2$ in
Lemma `\label{lemma-L3}`. -/
private theorem stochGe_crossOriginHitTime_finiteLZeroSet_symm_of_m {r s m ρ : ℕ}
    (hm1 : 1 ≤ m) (h2ms : 2 * m ≤ s) (hsr : s < r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s s) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(((m * (r - m + 1) : ℕ) : ℝ) / ((1 + m : ℕ) : ℝ)))) := by
  have hm0 : 0 < m := by omega
  have hr0 : 0 < r := by omega
  set γ : ℝ := ((m * (r - m + 1) : ℕ) : ℝ) / ((1 + m : ℕ) : ℝ)
  have hγ : 0 < γ :=
    div_pos (by exact_mod_cast (by nlinarith : 0 < m * (r - m + 1))) (by positivity)
  refine stochGe_crossOriginHitTime_of_periodic_density_isLittleO hρ hγ fun n hn_top hno ε hε ↦ ?_
  let a : unitInterval → ℝ := fun p ↦ (n p : ℝ) * (p : ℝ) ^ γ
  have ha_zero : Tendsto a smallProbFilter (nhds 0) :=
    tendsto_mul_rpow_zero_of_isLittleO_rpow_neg hno
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < a p := by
    filter_upwards [eventually_pos_smallProbFilter,
      hn_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with p hp hn
    exact mul_pos hn (Real.rpow_pos_of_pos hp _)
  let M : unitInterval → ℕ :=
    fun p ↦ max (2 * r * ρ + 1) ⌊(a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ))))⌋₊
  have hM_top : Tendsto (fun p ↦ (M p : ℝ)) smallProbFilter atTop := by
    have hinv : Tendsto (fun p ↦ (a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ)))))
        smallProbFilter atTop := by
      have ha_nhds : Tendsto a smallProbFilter (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero ha_pos
      have h1 : Tendsto (fun p ↦ (a p)⁻¹ ^ (1 / (4 * (m : ℝ) * (r : ℝ))))
          smallProbFilter atTop :=
        (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (4 * (m : ℝ) * (r : ℝ)))).comp
          (tendsto_inv_nhdsGT_zero.comp ha_nhds)
      refine h1.congr' ?_
      filter_upwards [ha_pos] with p hap
      rw [Real.inv_rpow hap.le, Real.rpow_neg hap.le]
    refine tendsto_atTop_mono (fun p ↦ ?_) (tendsto_atTop_add_const_right _ (-1 : ℝ) hinv)
    have hfl : (a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ)))) - 1 ≤
        (⌊(a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ))))⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ)))))]
    exact hfl.trans (Nat.cast_le.mpr (le_max_right _ _))
  let Cconst : ℝ := 2 * ((m * m ^ m : ℕ) : ℝ) * ((7 * r : ℕ) : ℝ) ^ (2 * m * r)
  let rhs : unitInterval → ℝ := fun p ↦
    2 * ((m * m ^ m : ℕ) : ℝ) * ((7 * r * M p : ℕ) : ℝ) ^ (2 * m * r) * (a p) ^ (1 + m)
  have hrhs_zero : Tendsto rhs smallProbFilter (nhds 0) := by
    have hexp_pos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) - 1 / 2 := by
      have : (2 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 1 + m)
      linarith
    have ha_pow : Tendsto (fun p ↦ (a p) ^ (((1 + m : ℕ) : ℝ) - 1 / 2))
        smallProbFilter (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (((1 + m : ℕ) : ℝ) - 1 / 2)) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun x : ℝ ↦ x ^ (((1 + m : ℕ) : ℝ) - 1 / 2)) :=
          continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le
        have h0_eq : (0 : ℝ) ^ (((1 + m : ℕ) : ℝ) - 1 / 2) = 0 := Real.zero_rpow hexp_pos.ne'
        simpa only [h0_eq] using hc.tendsto 0
      exact h0.comp ha_zero
    have hbound : ∀ᶠ p : unitInterval in smallProbFilter,
        rhs p ≤ Cconst * (a p) ^ (((1 + m : ℕ) : ℝ) - 1 / 2) := by
      filter_upwards [ha_pos,
        hM_top.eventually (Filter.eventually_ge_atTop ((2 * r * ρ + 2 : ℕ) : ℝ))]
          with p hap hMbig
      have hM_le : (M p : ℝ) ≤ (a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ)))) := by
        have hgt : 2 * r * ρ + 1 < M p := by
          have : 2 * r * ρ + 2 ≤ M p := by exact_mod_cast hMbig
          omega
        have hMeq : M p = ⌊(a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ))))⌋₊ := by
          dsimp only [M] at hgt ⊢; omega
        rw [hMeq]; exact Nat.floor_le (Real.rpow_nonneg hap.le _)
      have hMpow : (M p : ℝ) ^ (2 * m * r) ≤ (a p) ^ (-(1 / 2 : ℝ)) := by
        calc (M p : ℝ) ^ (2 * m * r)
            ≤ ((a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ))))) ^ (2 * m * r) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
          _ = (a p) ^ (-(1 / (4 * (m : ℝ) * (r : ℝ))) * ((2 * m * r : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hap.le]
          _ = (a p) ^ (-(1 / 2 : ℝ)) := by
              congr 1; push_cast
              have hm0' : (m : ℝ) ≠ 0 := by positivity
              have hr0' : (r : ℝ) ≠ 0 := by positivity
              field_simp; ring
      have hcomb : (a p) ^ (-(1 / 2 : ℝ)) * (a p) ^ (1 + m) =
          (a p) ^ (((1 + m : ℕ) : ℝ) - 1 / 2) := by
        rw [← Real.rpow_natCast (a p) (1 + m), ← Real.rpow_add hap]; congr 1; ring
      have hCnn : 0 ≤ Cconst := by dsimp only [Cconst]; positivity
      have hWmul : ((7 * r * M p : ℕ) : ℝ) ^ (2 * m * r) =
          ((7 * r : ℕ) : ℝ) ^ (2 * m * r) * (M p : ℝ) ^ (2 * m * r) := by
        rw [show (7 * r * M p : ℕ) = (7 * r) * M p by ring, Nat.cast_mul, mul_pow]
      dsimp only [rhs]
      rw [hWmul]
      calc 2 * ((m * m ^ m : ℕ) : ℝ) * (((7 * r : ℕ) : ℝ) ^ (2 * m * r) *
            (M p : ℝ) ^ (2 * m * r)) * (a p) ^ (1 + m)
          = Cconst * ((M p : ℝ) ^ (2 * m * r) * (a p) ^ (1 + m)) := by dsimp only [Cconst]; ring
        _ ≤ Cconst * ((a p) ^ (-(1 / 2 : ℝ)) * (a p) ^ (1 + m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMpow (pow_nonneg hap.le _)) hCnn
        _ = Cconst * (a p) ^ (((1 + m : ℕ) : ℝ) - 1 / 2) := by rw [hcomb]
    refine squeeze_zero' (Eventually.of_forall fun p ↦ ?_) hbound ?_
    · have ha_nn : 0 ≤ a p :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (unitInterval.nonneg p) _)
      dsimp only [rhs]; positivity
    · simpa using ha_pow.const_mul Cconst
  refine squeeze_zero' (Eventually.of_forall fun p ↦ ENNReal.toReal_nonneg) ?_ hrhs_zero
  filter_upwards [eventually_pos_smallProbFilter, ha_pos,
    hn_top.eventually (Filter.eventually_ge_atTop (max 1 (4 * (r : ℝ) / ε + 1))),
    hM_top.eventually (Filter.eventually_ge_atTop (4 * (r : ℝ) / ε + 1))] with p hp hap hnb hMb
  have hn1 : 1 ≤ n p := by
    have : (1 : ℝ) ≤ (n p : ℝ) := (le_max_left _ _).trans hnb
    exact_mod_cast this
  have hM2 : 2 * r * ρ + 1 ≤ M p := le_max_left _ _
  have hM1 : 1 ≤ M p := by omega
  have hsub_ev : {ξ₀ : Set (ℤ × ℤ) | ε * (n p : ℝ) ^ 2 ≤
      ((crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard : ℝ)} ⊆
      {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} ∪
        {ξ₀ | l3BadHoriz r m (n p) (M p) (Prod.swap '' ξ₀)} := by
    intro ξ₀ hdens
    by_contra hnot
    obtain ⟨hnotH, hnotV⟩ : ¬ l3BadHoriz r m (n p) (M p) ξ₀ ∧
        ¬ l3BadHoriz r m (n p) (M p) (Prod.swap '' ξ₀) := by
      simpa [Set.mem_union] using hnot
    set f := slowSatRun r s ρ (n p) (M p) ξ₀
    have hvalid : IsValidSlowSatRun r s ρ (n p) (M p) ξ₀ f :=
      isValidSlowSatRun_slowSatRun r s ρ (n p) (M p) ξ₀
    have hsep : ∀ t,
        (∀ y₀ ∈ Finset.Ico (0 : ℤ) (n p),
          #((f t).horizH ∩ torusInterval (n p) y₀ (3 * r * M p)) < m) ∧
        (∀ x₀ ∈ Finset.Ico (0 : ℤ) (n p),
          #((f t).vertV ∩ torusInterval (n p) x₀ (3 * r * M p)) < m) := by
      intro t; by_contra hbad
      let P : ℕ → Prop := fun k ↦
        (∃ y₀ ∈ Finset.Ico (0 : ℤ) (n p),
          m ≤ #((f k).horizH ∩ torusInterval (n p) y₀ (3 * r * M p))) ∨
        (∃ x₀ ∈ Finset.Ico (0 : ℤ) (n p),
          m ≤ #((f k).vertV ∩ torusInterval (n p) x₀ (3 * r * M p)))
      have hPt : P t := by
        by_cases hH : ∀ y₀ ∈ Finset.Ico (0 : ℤ) (n p),
            #((f t).horizH ∩ torusInterval (n p) y₀ (3 * r * M p)) < m
        · right; push Not at hbad; exact hbad hH
        · left; push Not at hH; exact hH
      classical
      let k := Nat.find (⟨t, hPt⟩ : ∃ u, P u)
      have hkP : P k := Nat.find_spec (⟨t, hPt⟩ : ∃ u, P u)
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | hp'
        · rw [h0] at hkP
          have h0eq := ((isValidSlowSatRun_def ..).mp hvalid).1
          simp [P, h0eq] at hkP; omega
        · exact hp'
      have hprev : ¬ P (k - 1) := Nat.find_min (⟨t, hPt⟩ : ∃ u, P u) (by omega : k - 1 < k)
      have hnoH_p : ∀ y₀ ∈ Finset.Ico (0 : ℤ) (n p),
          #((f (k - 1)).horizH ∩ torusInterval (n p) y₀ (3 * r * M p)) < m := by
        intro y₀ hy₀; by_contra hge; push Not at hge
        exact hprev (Or.inl ⟨y₀, hy₀, hge⟩)
      have hnoV_p : ∀ x₀ ∈ Finset.Ico (0 : ℤ) (n p),
          #((f (k - 1)).vertV ∩ torusInterval (n p) x₀ (3 * r * M p)) < m := by
        intro x₀ hx₀; by_contra hge; push Not at hge
        exact hprev (Or.inr ⟨x₀, hx₀, hge⟩)
      have hkeq : k = (k - 1) + 1 := by omega
      rw [hkeq] at hkP
      rcases ((isValidSlowSatRun_def ..).mp hvalid).2.2 (k - 1) with
        h | ⟨yStar, hyStarI, hyStarH, hyStarSat, h⟩ |
        ⟨xStar, hxStarI, hxStarV, hxStarSat, h⟩ | ⟨_, _, _, _, _, _, h⟩
      · dsimp only [P] at hkP; rw [h] at hkP; exact hprev hkP
      · rcases hkP with ⟨y₀, _, hge⟩ | hV
        · rw [h] at hge
          exact hnotH (l3_horiz_cluster_implies_bad hm1 h2ms hsr hn1 hM2 hvalid hnoH_p hnoV_p
            hyStarI hyStarH hyStarSat hge)
        · rw [h] at hV; exact hprev (Or.inr hV)
      · rcases hkP with hH | ⟨x₀, _, hge⟩
        · rw [h] at hH; exact hprev (Or.inl hH)
        · rw [h] at hge
          have hxStarSat' : IsHorizMSat r (n p) (M p) ((f (k - 1)).swap.eff (n p)) xStar := by
            rw [slowSatState_swap_eff, isHorizMSat_swap_iff]; exact hxStarSat
          exact hnotV (l3_horiz_cluster_implies_bad hm1 h2ms hsr hn1 hM2 hvalid.swap hnoV_p hnoH_p
            hxStarI hxStarV hxStarSat' hge)
      · dsimp only [P] at hkP; rw [h] at hkP; exact hprev hkP
    obtain ⟨T, _, hdom, hnoSat⟩ := exists_slowSatRun_stable r s ρ (n p) (M p) ξ₀
    have hHcard : #(f T).horizH ≤ (n p / M p + 1) * m :=
      card_le_of_inter_torusInterval_le (k := m) hn1 hM1
        ((((isValidSlowSatRun_def ..).mp hvalid).2.1 T).2.1) fun y₀ hy₀ ↦ by
          have hsub : (f T).horizH ∩ torusInterval (n p) y₀ (M p) ⊆
              (f T).horizH ∩ torusInterval (n p) y₀ (3 * r * M p) :=
            Finset.inter_subset_inter_left (torusInterval_mono_len (n p) y₀ (by nlinarith))
          exact (Finset.card_le_card hsub).trans ((hsep T).1 y₀ hy₀).le
    have hnc : (crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard ≤
        (n p / M p + 1) * n p * (2 * r) := by
      have h1 := (Set.ncard_le_ncard hdom
        ((latticeBox2D (n p)).finite_toSet.subset (hvalid.eff_subset_box T))).trans
        (ncard_le_of_saturated_rows (by omega : 1 ≤ r) hn1 hM1 (hvalid.eff_subset_box T)
          ((((isValidSlowSatRun_def ..).mp hvalid).2.1 T).2.1) hnoSat)
      calc _ ≤ #(f T).horizH * n p + n p * ((n p / M p + 1) * (r - 1)) := h1
        _ ≤ (n p / M p + 1) * m * n p + n p * ((n p / M p + 1) * (r - 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hHcard) _
        _ = (n p / M p + 1) * n p * (m + (r - 1)) := by ring
        _ ≤ (n p / M p + 1) * n p * (2 * r) := Nat.mul_le_mul_left _ (by omega)
    have hnc_r : ((crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard : ℝ) <
        ε * (n p : ℝ) ^ 2 := by
      have hdiv : ((n p / M p : ℕ) : ℝ) ≤ (n p : ℝ) / (M p : ℝ) := Nat.cast_div_le
      have hM_lt : (2 * (r : ℝ)) / (M p : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 4 * (r : ℝ) / ε < (M p : ℝ) := by linarith
        have := (div_lt_iff₀ hε).mp h1; linarith
      have hn_lt : (2 * (r : ℝ)) / (n p : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 4 * (r : ℝ) / ε < (n p : ℝ) :=
          lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hnb)
        have := (div_lt_iff₀ hε).mp h1; linarith
      have h1 : ((crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard : ℝ) ≤
          ((n p : ℝ) / (M p : ℝ) + 1) * (n p : ℝ) * (2 * (r : ℝ)) := by
        have hnat : ((crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard : ℝ) ≤
            (((n p / M p : ℕ) : ℝ) + 1) * (n p : ℝ) * (2 * (r : ℝ)) := by exact_mod_cast hnc
        exact hnat.trans (by gcongr)
      have h2 : ((n p : ℝ) / (M p : ℝ) + 1) * (n p : ℝ) * (2 * (r : ℝ)) =
          (2 * (r : ℝ) / (M p : ℝ) + 2 * (r : ℝ) / (n p : ℝ)) * (n p : ℝ) ^ 2 := by
        have hnpos : (n p : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h2] at h1
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (by linarith) (by positivity))
    exact not_le.mpr hnc_r hdens
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    ProbabilityTheory.measurable_image_set_of_injective hbi.injective
  have hswap_eq : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | l3BadHoriz r m (n p) (M p) (Prod.swap '' ξ₀)} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} := by
    calc _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (Set.image Prod.swap ⁻¹' {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀}) := rfl
      _ = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
          {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} :=
          (map_measureReal_apply hmeas (measurableSet_l3BadHoriz r m (n p) (M p))).symm
      _ = _ := by rw [map_image_setBernoulli_univ_of_bijective hbi p]
  have hap_eq : (n p : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1)) = (a p) ^ (1 + m) := by
    dsimp only [a, γ]
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _) (1 + m), ← Real.rpow_mul hp.le,
      ← Real.rpow_natCast (p : ℝ) (m * (r - m + 1))]
    congr 2; field_simp
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ (n p) ξ₀).ncard : ℝ)}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          ({ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} ∪
            {ξ₀ | l3BadHoriz r m (n p) (M p) (Prod.swap '' ξ₀)}) := measureReal_mono hsub_ev
    _ ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} +
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | l3BadHoriz r m (n p) (M p) (Prod.swap '' ξ₀)} := measureReal_union_le _ _
    _ = 2 * (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l3BadHoriz r m (n p) (M p) ξ₀} := by
        rw [hswap_eq]; ring
    _ ≤ 2 * (((m * m ^ m : ℕ) : ℝ) * ((7 * r * M p : ℕ) : ℝ) ^ (2 * m * r) *
          (n p : ℝ) ^ (1 + m) * (p : ℝ) ^ (m * (r - m + 1))) :=
        mul_le_mul_of_nonneg_left (l3BadHoriz_prob_le hm1 (by omega) hn1 hM1 p) (by norm_num)
    _ = rhs p := by
        dsimp only [rhs]
        rw [mul_assoc _ ((n p : ℝ) ^ (1 + m)), hap_eq]; ring

/-- Lower bound of Lemma `\label{lemma-L3}` (repaired for $2 \le s < r$ per Erratum #2):
$T \gtrsim p^{-\gamma_\ell}$ for `finiteLZeroSet r s s`. -/
theorem stochGe_crossOriginHitTime_finiteLZeroSet_symm {r s ρ : ℕ}
    (hs : 2 ≤ s) (hsr : s < r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s s) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-finiteL3LowerGamma r s)) :=
  stochGe_crossOriginHitTime_finiteLZeroSet_symm_of_m
    (finiteL3HatM_pos hs) (finiteL3HatM_le_half r s) hsr hρ

/-- Lower power of Lemma `\label{lemma-L3}` (repaired for $2 \le s < r$ per Erratum #2):
`finiteL3LowerGamma r s` is a lower power of `finiteLZeroSet r s s`. -/
theorem isLowerPower_finiteLZeroSet_symm {r s ρ : ℕ}
    (hs : 2 ≤ s) (hsr : s < r) (hρ : 1 ≤ ρ) :
    IsLowerPower (finiteLZeroSet r s s) ρ (finiteL3LowerGamma r s) :=
  isLowerPower_of_stochGe (finiteL3LowerGamma_pos hs)
    (stochGe_crossOriginHitTime_finiteLZeroSet_symm hs hsr hρ)

end LemmaL3

end

end Papers.arxiv_2305_04378

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v1, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2304_01868.CaseAOddClaims

import PaperLib.Dynamics.Ergodic.PartialRigidity
import PaperLib.Dynamics.Ergodic.SkewErgodicity
import PaperLib.Dynamics.Teichmuller.RauzyVeech.Towers
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2304_01868.SymmetricIET
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Case A (Odd Alphabet Size `d ≥ 3`): Partial Rigidity and Ergodicity

Completes Section 7, Case A (odd alphabet size `d = Fintype.card 𝒜 ≥ 3`) of Przemysław Berk and
Frank Trujillo, *"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"*
(`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms, building on the
claims proved in `Papers.arxiv_2304_01868.CaseAOddClaims`.

## Main declarations

- `birkhoffSum_antisymCocycle_oddRigidityTime_eq_neg_one`: `S_h f = -1` on the Rohlin tower `Ξ_k`.
- `ergodic_skewProduct_antisym_of_odd_renorm`,
  `ergodic_skewProduct_antisym_of_odd_renorm_of_loop`: ergodicity of the antisymmetric
  `ℤ`-skew product via partial rigidity and `-1 ∈ essentialValues`.

## Source correspondence & formalization notes

Corresponds to `one-half_v6_essential_one.tex`, Section 7, Case A
(lines 950–1011). Line 979 states `Leb(Ξ_k) = q_k · λ^{n_k}_α` instead of `q_k · λ^{n_k}_α / 5`
(line 985 already uses the correct factor `10 d ρ(γ) Leb(Ξ_k)`). See `## Formalization Notes` in
`Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

section VanishingAndTower

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma hind_ne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    ∀ k < n, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) := fun k _ ↦ hind.2 k

omit [Nonempty 𝒜] in
private lemma len_le_ietTotalLength {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (α : 𝒜) :
    v α ≤ ietTotalLength v := by
  rw [ietTotalLength_apply]
  exact Finset.single_le_sum (fun β _ ↦ hv.nonneg β) (Finset.mem_univ α)

private lemma len_le_two_mul (hd3 : 3 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ}
    (hv : IsPosLengthVec v) (hmem : rvProj v ∈ simplexSetOdd 𝒜) (α β : 𝒜) :
    v α ≤ 2 * v β := by
  have hA1 := (abs_lt.mp (abs_sub_lt_of_rvProj_mem_simplexSetOdd hd3 hv hmem β α β)).2
  have hd_ge3 : (3 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast hd3
  have h2 : v β / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) ≤ v β / 360 :=
    div_le_div_of_nonneg_left (hv.nonneg β) (by norm_num) (by nlinarith)
  linarith [hv.pos β]

/-- Constant Birkhoff sum `S_h f(x) = -1` on the Rohlin tower built over
`B = T^j (c^n_α + λ^n_α / 5, c^n_α + 2 λ^n_α / 5)` of height `minTowerHeight n π ℓ`. -/
theorem birkhoffSum_antisymCocycle_oddRigidityTime_eq_neg_one {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2})
    {i : ℕ} (hi : i < minTowerHeight n π ℓ) {x : ℝ}
    (hx : x ∈ (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ''
      ((ietMap π ℓ)^[j] '' Ioo (rvCenter n π ℓ α + rauzyVeechLenIter n π ℓ α / 5)
        (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5))) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (oddRigidityTime π ℓ n α) x = -1 := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  obtain ⟨_, ⟨z, hzB, rfl⟩, rfl⟩ := hx
  have hzJ : z ∈ Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
      (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5) :=
    ⟨by linarith [hzB.1, hℓn.pos α], hzB.2⟩
  have hA4 := claimA4_birkhoffSum_sub_half hπ hd_odd hd3 hℓ_sum hind hperm hodd hj hhalf_lvl
    hhalf_proj hi ⟨_, ⟨z, hzJ, rfl⟩, rfl⟩
  have hzero := birkhoffSum_antisymCocycle_oddRigidityTime_half_eq_zero hπ hd_odd hd3 hℓ_sum hind
    havoid hperm hodd hj hhalf_lvl hhalf_proj
  obtain ⟨hp_mem, _, hp_it⟩ := rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd2 hind.1
    (hind_ne hind n) hj (by rwa [hperm])
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
    (hind_ne hind n) α hj
  obtain ⟨hJ_sub, _, _, _⟩ := claimA3_rigidity_interval hπ hd3 hind hperm hodd α
  have hz_Ioo := hJ_sub hzJ
  have hp_close :=
    claimA2_proj_close_to_center hπ hd_odd hd3 hind hperm hodd hj hhalf_lvl hhalf_proj
  have hgt_half : (1 / 2 : ℝ) < (ietMap π ℓ)^[j] z := by
    have h1 := hδ _ (by rw [hperm]; exact Ioo_subset_Ico_self hz_Ioo)
    have h2 := hδ _ hp_mem; rw [abs_lt] at hp_close; linarith [hzB.1]
  have hlt_one : (ietMap π ℓ)^[j] z < 1 := by
    obtain ⟨a, _, hIoo, _, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm α hj
    exact lt_of_lt_of_le ((hIoo.symm ▸ ⟨z, hz_Ioo, rfl⟩ :
      (ietMap π ℓ)^[j] z ∈ Ioo a (a + rauzyVeechLenIter n π ℓ α)).2) ha1
  rw [hzero, sub_zero, iterate_ietMap_zpow_neg,
    antisymCocycle_of_mem_right ⟨hgt_half, hlt_one⟩] at hA4
  exact hA4

end VanishingAndTower

/-! ### 7. Partial Rigidity Sequence and Ergodicity (Main Result of Case A) -/

section Ergodicity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma exists_strictMono_subseq_of_tendsto_atTop {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (g ∘ φ) := by
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ g k < g m := fun k ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually_ge_atTop (g k + 1))
    exact ⟨max N (k + 1), by omega, by have := hN _ (le_max_left N (k + 1)); omega⟩
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (hstep prev).choose)
  exact ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (hstep (φ m)).choose_spec.1,
    strictMono_nat_of_lt_succ fun m ↦ (hstep (φ m)).choose_spec.2⟩

private lemma rvZeroPerm_injective : Function.Injective (rvZeroPerm (𝒜 := 𝒜)) := by
  intro π₁ π₂ h
  have htop : π₁.top = π₂.top := by
    have := congrArg PermPair.top h; rwa [rvZeroPerm_top, rvZeroPerm_top] at this
  have hα : topRightLabel π₁ = topRightLabel π₂ := by
    rw [topRightLabel_def, topRightLabel_def, htop]
  have hk : π₁.bot (topRightLabel π₁) = π₂.bot (topRightLabel π₂) := by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot (topRightLabel π₁)) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply] at hb
    conv_rhs at hb => rw [hα]
    exact Fin.ext <| (coe_rvCycle_of_le (k := π₁.bot (topRightLabel π₁))
      (i := π₁.bot (topRightLabel π₁)) le_rfl).symm.trans <|
      (congrArg Fin.val hb).trans (coe_rvCycle_of_le (k := π₂.bot (topRightLabel π₂))
        (i := π₂.bot (topRightLabel π₂)) le_rfl)
  have hbot : π₁.bot = π₂.bot := Equiv.ext fun α ↦ by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot α) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply, hk] at hb
    exact (rvCycle (π₂.bot (topRightLabel π₂))).injective hb
  exact PermPair.ext htop hbot

private lemma fvStepPerm_injective (t : Bool) : Function.Injective (fvStepPerm (𝒜 := 𝒜) t) := by
  cases t with
  | false =>
    intro π₁ π₂ h; rw [fvStepPerm_false, fvStepPerm_false] at h; exact rvZeroPerm_injective h
  | true =>
    intro π₁ π₂ h; rw [fvStepPerm_true, fvStepPerm_true] at h
    have h1 := congrArg PermPair.swap h; rw [PermPair.swap_swap, PermPair.swap_swap] at h1
    have h3 := congrArg PermPair.swap (rvZeroPerm_injective h1)
    rwa [PermPair.swap_swap, PermPair.swap_swap] at h3

private lemma fvPathPerm_injective (γ : List Bool) :
    Function.Injective (fvPathPerm (𝒜 := 𝒜) γ) := by
  induction γ with
  | nil => intro π₁ π₂ h; simpa using h
  | cons t ts ih =>
    intro π₁ π₂ h; rw [fvPathPerm_cons, fvPathPerm_cons] at h
    exact fvStepPerm_injective t (ih h)

private lemma dist_lt_of_mem_tower {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) {i : ℕ} (hi : i < minTowerHeight n π ℓ) {x : ℝ}
    (hx : x ∈ (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ''
      ((ietMap π ℓ)^[j] '' Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
        (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5))) :
    |(ietMap π ℓ)^[oddRigidityTime π ℓ n α] x - x| <
      ietTotalLength (rauzyVeechLenIter n π ℓ) := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  obtain ⟨_, ⟨z, hzJ, rfl⟩, rfl⟩ := hx
  set ℓn := rauzyVeechLenIter n π ℓ; set α' := symmPartner π α
  set h := oddRigidityTime π ℓ n α; set e := ietRealPerm π hind.1.nonneg
  obtain ⟨hJ_sub, _, hbwd, ⟨δh, hδh_lt, hstep_all⟩⟩ :=
    claimA3_rigidity_interval hπ hd3 hind hperm hodd α
  obtain ⟨hTni_z_Ioo, hTni_z_eq⟩ := hbwd z hzJ
  obtain ⟨hz_step, _, hz_fwd_Ioo, _, hTni_fwd_Ioo, hTni_diff, _, _⟩ := hstep_all z hzJ
  have hℓα_le := len_le_ietTotalLength hℓn α; have hpos_α := hℓn.pos α
  by_cases hij : i ≤ j
  · obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) α (show j - i < rauzyTowerHeightIter π ℓ n α by omega)
    rw [hperm] at hδ
    have hx_eq := zpow_neg_iterate_of_le π hind.1.nonneg hij z
    rw [show (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
        (ietMap π ℓ)^[j - i] ((ietMap π ℓ)^[h] z) by
        rw [hx_eq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply],
      hx_eq, hδ _ (Ioo_subset_Ico_self hz_fwd_Ioo), hδ _ (Ioo_subset_Ico_self (hJ_sub hzJ)),
      hz_step, show z + δh + δ - (z + δ) = δh by ring]
    linarith
  · push Not at hij
    have hi_lt' : i < rauzyTowerHeightIter π ℓ n α' :=
      lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α')
    obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) α'
      (show rauzyTowerHeightIter π ℓ n α' - (i - j) < rauzyTowerHeightIter π ℓ n α' by omega)
    rw [hperm] at hδ
    have hx_eq : (e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z) =
        (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n α' - (i - j)] (ietMap π.swap ℓn z) := by
      rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt', hTni_z_eq]
    have hret_fwd : (e ^ (-(rauzyTowerHeightIter π ℓ n α' : ℤ))) ((ietMap π ℓ)^[h] z) =
        ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) := by
      have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd2 hind.1
        (hind_ne hind n) (β := α') (by rw [hperm]; exact Ioo_subset_Ico_self hTni_fwd_Ioo)
      rw [hperm, ietMap_ietMap_swap π hℓn.nonneg] at h1
      conv_lhs => rw [← h1]
      exact zpow_neg_iterate_ietMap hind.1.nonneg _ _
    have hTh_eq : (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
        (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n α' - (i - j)]
          (ietMap π.swap ℓn ((ietMap π ℓ)^[h] z)) := by
      rw [hx_eq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; congr 1
      rw [← hret_fwd, ← hTni_z_eq, ← ietRealPerm_zpow_natCast π hind.1.nonneg,
        ← ietRealPerm_zpow_natCast π hind.1.nonneg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, ← zpow_add, add_comm]
    rw [hTh_eq, hx_eq, hδ _ (Ioo_subset_Ico_self hTni_fwd_Ioo),
      hδ _ (Ioo_subset_Ico_self hTni_z_Ioo),
      show ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) + δ - (ietMap π.swap ℓn z + δ) = δh by
        linarith [hTni_diff]]
    linarith

private lemma symmDiff_rokhlinTower_subset {X : Type*} (T : X → X) (B : Set X) (q : ℕ) :
    symmDiff (⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) (T ⁻¹' ⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) ⊆
      B ∪ T^[q] ⁻¹' B := by
  intro x hx
  rcases hx with ⟨hxΞ, hxnot⟩ | ⟨hxpre, hxnot⟩
  · simp only [mem_iUnion, Finset.mem_range] at hxΞ
    obtain ⟨i, hi, hxi⟩ := hxΞ
    cases i with
    | zero => exact Or.inl (by simpa using hxi)
    | succ i' =>
      exfalso; apply hxnot
      simp only [mem_preimage, mem_iUnion, Finset.mem_range]
      exact ⟨i', by omega, by simpa only [mem_preimage, ← iterate_succ_apply] using hxi⟩
  · simp only [mem_preimage, mem_iUnion, Finset.mem_range] at hxpre
    obtain ⟨i, hi, hxi⟩ := hxpre
    by_cases hlast : i + 1 < q
    · exfalso; apply hxnot
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨i + 1, hlast, by simpa only [mem_preimage, iterate_succ_apply] using hxi⟩
    · have heq : i + 1 = q := by omega
      exact Or.inr (by simpa only [mem_preimage, ← heq, iterate_succ_apply] using hxi)

/-- **Main Theorem of Case A (odd `d ≥ 3`)**: if a normalized ergodic symmetric IET with odd
alphabet size `d ≥ 3` avoids all left endpoints along the two-sided orbit of `1/2`, has
`ietTotalLength (rauzyVeechLenIter n π ℓ) → 0`, and admits a strictly increasing sequence `n_k` of
returns to `π` inside `simplexSetOdd 𝒜` following a positive Rauzy path `γ` and preserving the set
of centers union midpoint, then the antisymmetric `ℤ`-skew product is ergodic. -/
theorem ergodic_skewProduct_antisym_of_odd_renorm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (herg : Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    (htend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0))
    (γ : List Bool) (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hgn : ∀ k, γ.length ≤ n k)
    (hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (hodd : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetOdd 𝒜)
    (hpos : ∀ k, IsPositiveRauzyPath (rauzyVeechPermIter (n k - γ.length) π ℓ) γ)
    (hword : ∀ k, rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
      (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ)
    (hproj_eq : ∀ k,
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2}) :
    Ergodic (skewProduct (unitIETMap π hind.1.nonneg hℓ_sum) antisymCocycleUnit)
      (unitIntervalMeasure.prod Measure.count) := by
  classical
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2
  have hhalf_int : (1 / 2 : ℝ) ∈ ietInterval ℓ := by rw [ietInterval_def, hℓ_sum]; norm_num
  have hloc : ∀ k : ℕ, ∃ (α : 𝒜) (j : ℕ), j < rauzyTowerHeightIter π ℓ (n k) α ∧
      (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter (n k) π ℓ) α := by
    intro k
    obtain ⟨α, j, _, hj, hp_mem, hp_it, _⟩ :=
      exists_lt_rauzyTowerHeightIter_iterate_rauzyProj_eq hπ_irred hd2 hind (n k) hhalf_int
    rw [hperm k] at hp_mem; exact ⟨α, j, hj, ⟨rauzyProj π ℓ (n k) (1 / 2), hp_mem, hp_it⟩⟩
  let αOf : ℕ → 𝒜 := fun k ↦ (hloc k).choose
  obtain ⟨α, hα_inf⟩ := Finite.exists_infinite_fiber αOf
  have hstep_α : ∀ M : ℕ, ∃ k : ℕ, M < k ∧ αOf k = α := fun M ↦ by
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hα_inf).exists_gt M
    exact ⟨k, hk_gt, hk_mem⟩
  let φ₁ : ℕ → ℕ := Nat.rec ((hstep_α 0).choose) (fun _ prev ↦ (hstep_α prev).choose)
  have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun m ↦ (hstep_α (φ₁ m)).choose_spec.1
  have hφ₁_eq : ∀ m : ℕ, αOf (φ₁ m) = α := fun m ↦ by
    cases m with
    | zero => exact (hstep_α 0).choose_spec.2
    | succ m => exact (hstep_α (φ₁ m)).choose_spec.2
  obtain ⟨ρ, hρ_pos, hρ_bd⟩ := exists_height_ratio_bound_for_rauzyPath (𝒜 := 𝒜) hd2 γ
  let n₁ : ℕ → ℕ := fun m ↦ n (φ₁ m)
  let j₁ : ℕ → ℕ := fun m ↦ (hloc (φ₁ m)).choose_spec.choose
  have hj₁_lt : ∀ m, j₁ m < rauzyTowerHeightIter π ℓ (n₁ m) α := fun m ↦ by
    have h := (hloc (φ₁ m)).choose_spec.choose_spec.1
    change j₁ m < rauzyTowerHeightIter π ℓ (n (φ₁ m)) (αOf (φ₁ m)) at h; rwa [hφ₁_eq m] at h
  have hhalf_lvl₁ : ∀ m, (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j₁ m] ''
      ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α := fun m ↦ by
    have h := (hloc (φ₁ m)).choose_spec.choose_spec.2
    change (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j₁ m] ''
      ietTopSubinterval π (rauzyVeechLenIter (n (φ₁ m)) π ℓ) (αOf (φ₁ m)) at h; rwa [hφ₁_eq m] at h
  have hhalf_proj₁ : ∀ m, rauzyProj π ℓ (n₁ m) (1 / 2) ∈
      Set.range (rvCenter (n₁ m) π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) / 2} :=
    fun m ↦ by rw [← hproj_eq (φ₁ m)]; exact ⟨1 / 2, Or.inr rfl, rfl⟩
  let e := ietRealPerm π hind.1.nonneg
  let eU := unitIETMeasurableEquiv π hind.1.nonneg hℓ_sum
  let TU := unitIETMap π hind.1.nonneg hℓ_sum
  have heU_eq : (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) = TU :=
    unitIETMeasurableEquiv_def π hind.1.nonneg hℓ_sum
  have herg_eU : Ergodic (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) unitIntervalMeasure :=
    heU_eq.symm ▸ herg
  have hmp_U := measurePreserving_unitIETMap π hind.1.nonneg hℓ_sum
  let B_R : ℕ → Set ℝ := fun m ↦
    (ietMap π ℓ)^[j₁ m] '' Ioo (rvCenter (n₁ m) π ℓ α + rauzyVeechLenIter (n₁ m) π ℓ α / 5)
      (rvCenter (n₁ m) π ℓ α + 2 * rauzyVeechLenIter (n₁ m) π ℓ α / 5)
  let B_U : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ Subtype.val ⁻¹' B_R m
  let q₁ : ℕ → ℕ := fun m ↦ minTowerHeight (n₁ m) π ℓ
  let h₁ : ℕ → ℕ := fun m ↦ oddRigidityTime π ℓ (n₁ m) α
  let Ξ_U : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ ⋃ i ∈ Finset.range (q₁ m), TU^[i] ⁻¹' B_U m
  have hB_Ioo : ∀ m, ∃ c : ℝ, B_R m = Ioo c (c + rauzyVeechLenIter (n₁ m) π ℓ α / 5) ∧
      B_R m ⊆ Ico (0 : ℝ) 1 := fun m ↦ by
    obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind (n₁ m)) α (hj₁_lt m)
    rw [hperm (φ₁ m)] at hδ
    obtain ⟨hJ_sub, _, _, _⟩ :=
      claimA3_rigidity_interval hπ hd3 hind (hperm (φ₁ m)) (hodd (φ₁ m)) α
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ m)
    have hsub_top : Ioo (rvCenter (n₁ m) π ℓ α + rauzyVeechLenIter (n₁ m) π ℓ α / 5)
        (rvCenter (n₁ m) π ℓ α + 2 * rauzyVeechLenIter (n₁ m) π ℓ α / 5) ⊆
          ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α := fun z hz ↦
      Ioo_subset_Ico_self (hJ_sub ⟨by linarith [hz.1, hℓn.pos α], hz.2⟩)
    refine ⟨rvCenter (n₁ m) π ℓ α + rauzyVeechLenIter (n₁ m) π ℓ α / 5 + δ, ?_, ?_⟩
    · rw [show B_R m = (ietMap π ℓ)^[j₁ m] '' _ from rfl,
        image_Ioo_of_eq_add (fun z hz ↦ hδ z (hsub_top hz))]; congr 1; ring
    · rintro _ ⟨z, hz, rfl⟩
      have hm := ((bijOn_ietMap π hind.1.nonneg).iterate (j₁ m)).mapsTo
        (ietInterval_rauzyVeechLenIter_subset hπ_irred hd2 hind (n₁ m)
          (ietTopSubinterval_subset_ietInterval π hℓn.nonneg α (hsub_top hz)))
      rwa [ietInterval_def, hℓ_sum] at hm
  have hB_meas : ∀ m, MeasurableSet (B_U m) := fun m ↦ by
    obtain ⟨_, hc, _⟩ := hB_Ioo m; exact measurable_subtype_coe (hc.symm ▸ measurableSet_Ioo)
  have hB_vol : ∀ m, unitIntervalMeasure (B_U m) =
      ENNReal.ofReal (rauzyVeechLenIter (n₁ m) π ℓ α / 5) := fun m ↦ by
    obtain ⟨_, hc, hsub⟩ := hB_Ioo m
    rw [unitIntervalMeasure_apply,
      show Subtype.val '' B_U m = B_R m from Subset.antisymm
        (fun _ ⟨_, hx, hxz⟩ ↦ hxz ▸ hx) (fun z hz ↦ ⟨⟨z, hsub hz⟩, hz, rfl⟩),
      hc, Real.volume_Ioo]; congr 1; ring
  have hΞ_meas : ∀ m, MeasurableSet (Ξ_U m) := fun m ↦
    Finset.measurableSet_biUnion _ fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas m)
  have hΞ_disj : ∀ m, Set.Pairwise (↑(Finset.range (q₁ m)) : Set ℕ)
      (fun i₁ i₂ ↦ Disjoint (TU^[i₁] ⁻¹' B_U m) (TU^[i₂] ⁻¹' B_U m)) := by
    intro m i₁ hi₁ i₂ hi₂ hne_i; rw [Set.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ m)
    obtain ⟨hJ_sub, _, _, _⟩ :=
      claimA3_rigidity_interval hπ hd3 hind (hperm (φ₁ m)) (hodd (φ₁ m)) α
    have hB_sub : B_R m ⊆ (ietMap π ℓ)^[j₁ m] ''
        ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α := fun _ ⟨z, hz, hzx⟩ ↦
      ⟨z, Ioo_subset_Ico_self (hJ_sub ⟨by linarith [hz.1, hℓn.pos α], hz.2⟩), hzx⟩
    obtain ⟨z₁, hz₁, heq₁⟩ := hB_sub (by
      dsimp only [B_U, TU] at hx₁; simpa only [mem_preimage, coe_unitIETMap_iterate] using hx₁)
    obtain ⟨z₂, hz₂, heq₂⟩ := hB_sub (by
      dsimp only [B_U, TU] at hx₂; simpa only [mem_preimage, coe_unitIETMap_iterate] using hx₂)
    have hcontra : ∀ (a b : ℕ) (za zb : ℝ), a < b → b < q₁ m →
        za ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α →
        zb ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α →
        (ietMap π ℓ)^[j₁ m] za = (ietMap π ℓ)^[a] x.1 →
        (ietMap π ℓ)^[j₁ m] zb = (ietMap π ℓ)^[b] x.1 → False := by
      intro a b za zb hab hb hza hzb ha_eq hb_eq
      have hstep : (ietMap π ℓ)^[j₁ m] ((ietMap π ℓ)^[b - a] za) = (ietMap π ℓ)^[j₁ m] zb := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, ha_eq,
          ← Function.iterate_add_apply, show b - a + a = b by omega, hb_eq]
      have hinj : (ietMap π ℓ)^[b - a] za = zb := by
        have h1 := congrArg (e ^ (-(j₁ m : ℤ))) hstep
        rwa [zpow_neg_iterate_ietMap, zpow_neg_iterate_ietMap] at h1
      have hba_lt : b - a < rauzyTowerHeightIter π ℓ (n₁ m) α := by
        dsimp only [q₁] at hb; exact lt_of_lt_of_le (by omega) (minTowerHeight_le (n₁ m) π ℓ α)
      exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ_irred hd2 hind.1
        (hind_ne hind (n₁ m)) (by omega) hba_lt (by rw [hperm (φ₁ m)]; exact hza)
        (hinj.symm ▸ ietTopSubinterval_subset_ietInterval π hℓn.nonneg α hzb)
    exact (lt_or_gt_of_ne hne_i).elim (fun h ↦ hcontra i₁ i₂ z₁ z₂ h hi₂ hz₁ hz₂ heq₁ heq₂)
      (fun h ↦ hcontra i₂ i₁ z₂ z₁ h hi₁ hz₂ hz₁ heq₂ heq₁)
  have hΞ_vol : ∀ m, unitIntervalMeasure.real (Ξ_U m) =
      (q₁ m : ℝ) * (rauzyVeechLenIter (n₁ m) π ℓ α / 5) := fun m ↦ by
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ m)
    rw [Measure.real, measure_biUnion_finset (hΞ_disj m)
      (fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas m)),
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(hmp_U.iterate i).measure_preimage (hB_meas m).nullMeasurableSet, hB_vol m],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith [hℓn.pos α])]
  let c_low : ℝ := 1 / (10 * (Fintype.card 𝒜 : ℝ) * ρ)
  have hd_pos_R : (0 : ℝ) < Fintype.card 𝒜 := by exact_mod_cast (show 0 < Fintype.card 𝒜 by omega)
  have hc_low_pos : 0 < c_low := by positivity
  have hΞ_mem_Icc : ∀ m, unitIntervalMeasure.real (Ξ_U m) ∈ Icc c_low 1 := fun m ↦ by
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ m)
    refine ⟨?_, ?_⟩
    · obtain ⟨β₀, _, hβ₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (rauzyTowerHeightIter π ℓ (n₁ m))
      have hq_eq : q₁ m = rauzyTowerHeightIter π ℓ (n₁ m) β₀ := by
        dsimp only [q₁]; rw [minTowerHeight_def, hβ₀]
      have hratio_h : ∀ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ m) β : ℝ) ≤ ρ * (q₁ m : ℝ) := by
        intro β
        have hlt := hρ_bd π hπ_irred ℓ (n₁ m) (hgn (φ₁ m)) (fun k _ ↦ hind.2 k)
          (hpos (φ₁ m)) (hword (φ₁ m)) β β₀
        rw [← hq_eq] at hlt
        have hq_pos : (0 : ℝ) < (q₁ m : ℝ) := by
          exact_mod_cast (show 0 < q₁ m by
            rw [hq_eq]; exact rauzyTowerHeightIter_pos hπ_irred hd2 hind (n₁ m) β₀)
        exact ((div_lt_iff₀ hq_pos).mp hlt).le
      have hsum_le : (1 : ℝ) ≤ 10 * (Fintype.card 𝒜 : ℝ) * ρ * unitIntervalMeasure.real (Ξ_U m) :=
        calc (1 : ℝ)
            = ∑ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ m) β : ℝ) *
                rauzyVeechLenIter (n₁ m) π ℓ β := by
              rw [sum_rauzyTowerHeightIter_mul_lenIter hπ_irred hd2 hind (n₁ m), hℓ_sum]
          _ ≤ ∑ _β : 𝒜, (ρ * (q₁ m : ℝ)) * (2 * rauzyVeechLenIter (n₁ m) π ℓ α) :=
              Finset.sum_le_sum fun β _ ↦ mul_le_mul (hratio_h β)
                (len_le_two_mul hd3 hℓn (hodd (φ₁ m)) β α) (hℓn.nonneg β) (by positivity)
          _ = 10 * (Fintype.card 𝒜 : ℝ) * ρ * unitIntervalMeasure.real (Ξ_U m) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΞ_vol m]; ring
      exact (div_le_iff₀ (by positivity : 0 < 10 * (Fintype.card 𝒜 : ℝ) * ρ)).mpr (by linarith)
    · have hle : unitIntervalMeasure (Ξ_U m) ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := unitIntervalMeasure) (subset_univ (Ξ_U m))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hh₁_tendsto : Tendsto h₁ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hL_tend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ)) atTop (𝓝 0) :=
      htend.comp (hn_mono.comp hφ₁_mono).tendsto_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL_tend.eventually (gt_mem_nhds
      (by positivity : 0 < 5 * c_low / ((M : ℝ) + 1))))
    refine ⟨N, fun m hm ↦ ?_⟩
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ m)
    have hq_le_h : (q₁ m : ℝ) ≤ (h₁ m : ℝ) := by
      exact_mod_cast (minTowerHeight_le (n₁ m) π ℓ α).trans
        (rauzyTowerHeightIter_le_oddRigidityTime π ℓ (n₁ m) α)
    have hlow := (hΞ_mem_Icc m).1; rw [hΞ_vol m] at hlow
    have hprod : 5 * c_low ≤ (h₁ m : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) := by
      have := mul_le_mul hq_le_h (len_le_ietTotalLength hℓn α) (hℓn.nonneg α) (Nat.cast_nonneg _)
      linarith
    have hgt : (M : ℝ) < (h₁ m : ℝ) := by
      by_contra hle; push Not at hle
      have h1 : (h₁ m : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) <
          ((M : ℝ) + 1) * (5 * c_low / ((M : ℝ) + 1)) :=
        mul_lt_mul'' (by linarith) (hN m hm) (Nat.cast_nonneg _) hℓn.ietTotalLength_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
    exact_mod_cast hgt.le
  obtain ⟨δ, hδ_Icc, φ₂, hφ₂_mono, hφ₂_tend⟩ := isCompact_Icc.tendsto_subseq hΞ_mem_Icc
  obtain ⟨φ₃, hφ₃_mono, hh_strict⟩ :=
    exists_strictMono_subseq_of_tendsto_atTop (hh₁_tendsto.comp hφ₂_mono.tendsto_atTop)
  let φ : ℕ → ℕ := φ₂ ∘ φ₃
  let hSeq : ℕ → ℕ := fun m ↦ h₁ (φ m)
  let ΞSeq : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ Ξ_U (φ m)
  have hL_sub_tend :
      Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter (n₁ (φ m)) π ℓ)) atTop (𝓝 0) :=
    htend.comp ((hn_mono.comp hφ₁_mono).comp (hφ₂_mono.comp hφ₃_mono)).tendsto_atTop
  have hsymm_tend :
      Tendsto (fun m ↦ unitIntervalMeasure.real (symmDiff (ΞSeq m) (TU ⁻¹' ΞSeq m)))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hL_sub_tend
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ (φ m))
    have hB_real : unitIntervalMeasure.real (B_U (φ m)) =
        rauzyVeechLenIter (n₁ (φ m)) π ℓ α / 5 := by
      rw [Measure.real, hB_vol, ENNReal.toReal_ofReal (by linarith [hℓn.pos α])]
    have hpre_real : unitIntervalMeasure.real (TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) =
        rauzyVeechLenIter (n₁ (φ m)) π ℓ α / 5 := by
      rw [Measure.real, (hmp_U.iterate (q₁ (φ m))).measure_preimage
        (hB_meas (φ m)).nullMeasurableSet, ← Measure.real, hB_real]
    calc unitIntervalMeasure.real (symmDiff (Ξ_U (φ m)) (TU ⁻¹' Ξ_U (φ m)))
        ≤ unitIntervalMeasure.real (B_U (φ m) ∪ TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) :=
          measureReal_mono (symmDiff_rokhlinTower_subset TU (B_U (φ m)) (q₁ (φ m)))
      _ ≤ unitIntervalMeasure.real (B_U (φ m)) +
            unitIntervalMeasure.real (TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) := measureReal_union_le _ _
      _ = 2 * rauzyVeechLenIter (n₁ (φ m)) π ℓ α / 5 := by rw [hB_real, hpre_real]; ring
      _ ≤ ietTotalLength (rauzyVeechLenIter (n₁ (φ m)) π ℓ) := by
          linarith [len_le_ietTotalLength hℓn α, hℓn.pos α]
  have hmem_real_tower : ∀ (m : ℕ) (x : Ico (0 : ℝ) 1), x ∈ ΞSeq m →
      ∃ i < q₁ (φ m), x.1 ∈ (e ^ (-(i : ℤ))) '' B_R (φ m) := by
    intro m x hx
    simp only [ΞSeq, Ξ_U, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    refine ⟨i, hi, (ietMap π ℓ)^[i] x.1, ?_, zpow_neg_iterate_ietMap hind.1.nonneg i x.1⟩
    dsimp only [B_U, TU] at hxi; simpa only [mem_preimage, coe_unitIETMap_iterate] using hxi
  have hdist_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x ∈ ΞSeq m, dist x (TU^[hSeq m] x) < ε := by
    intro ε hε
    filter_upwards [hL_sub_tend.eventually (gt_mem_nhds hε)] with m hmL x hx
    obtain ⟨i, hi, hx_real⟩ := hmem_real_tower m x hx
    have hℓn := hind.isPosLengthVec hπ_irred hd2 (n₁ (φ m))
    have hx_J : x.1 ∈ (e ^ (-(i : ℤ))) '' ((ietMap π ℓ)^[j₁ (φ m)] ''
        Ioo (rvCenter (n₁ (φ m)) π ℓ α - 2 * rauzyVeechLenIter (n₁ (φ m)) π ℓ α / 5)
          (rvCenter (n₁ (φ m)) π ℓ α + 2 * rauzyVeechLenIter (n₁ (φ m)) π ℓ α / 5)) := by
      rcases hx_real with ⟨_, ⟨z, hzB, rfl⟩, hzx⟩
      exact ⟨_, ⟨z, ⟨by linarith [hzB.1, hℓn.pos α], hzB.2⟩, rfl⟩, hzx⟩
    rw [Subtype.dist_eq, Real.dist_eq, coe_unitIETMap_iterate, abs_sub_comm]
    exact (dist_lt_of_mem_tower hπ hd3 hind (hperm (φ₁ (φ m))) (hodd (φ₁ (φ m)))
      (hj₁_lt (φ m)) hi hx_J).trans hmL
  have hrig : IsPartialRigiditySeq (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1)
      unitIntervalMeasure δ hSeq ΞSeq := by
    rw [heU_eq, isPartialRigiditySeq_iff]
    exact ⟨lt_of_lt_of_le hc_low_pos hδ_Icc.1, hh_strict, fun m ↦ hΞ_meas (φ m),
      hφ₂_tend.comp hφ₃_mono.tendsto_atTop, hsymm_tend, hdist_ev⟩
  have hbirk_neg1 : ∀ᶠ m in atTop, ∀ x ∈ ΞSeq m,
      birkhoffSum (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) antisymCocycleUnit (hSeq m) x = -1 := by
    refine Eventually.of_forall fun m x hx ↦ ?_
    obtain ⟨i, hi, hx_real⟩ := hmem_real_tower m x hx
    rw [heU_eq, funext antisymCocycleUnit_apply, birkhoffSum_unitIETMap]
    exact birkhoffSum_antisymCocycle_oddRigidityTime_eq_neg_one hπ hd_odd hd3 hℓ_sum hind havoid
      (hperm (φ₁ (φ m))) (hodd (φ₁ (φ m))) (hj₁_lt (φ m)) (hhalf_lvl₁ (φ m))
      (hhalf_proj₁ (φ m)) hi hx_real
  have : Measure.InnerRegularCompactLTTop unitIntervalMeasure := by
    rw [unitIntervalMeasure_def]
    exact Measure.InnerRegularCompactLTTop.comap_subtype_coe measurableSet_Ico
  have hmem_ess := (mem_essentialValues_int_of_isPartialRigiditySeq (e := eU) herg_eU hrig
    hbirk_neg1).2
  have hskew := ergodic_skewProduct_int_of_mem_essentialValues (e := eU) herg_eU
    measurable_antisymCocycleUnit (Or.inr hmem_ess)
  rwa [heU_eq] at hskew

/-- Corollary of `ergodic_skewProduct_antisym_of_odd_renorm` when `γ` is a positive Rauzy loop at
`π` (`IsPositiveRauzyPath π γ` and `fvPathPerm γ π = π`). -/
theorem ergodic_skewProduct_antisym_of_odd_renorm_of_loop {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (herg : Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    (htend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0))
    (γ : List Bool) (hpos : IsPositiveRauzyPath π γ) (hloop : fvPathPerm γ π = π)
    (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hgn : ∀ k, γ.length ≤ n k)
    (hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (hodd : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetOdd 𝒜)
    (hword : ∀ k, rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
      (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ)
    (hproj_eq : ∀ k,
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2}) :
    Ergodic (skewProduct (unitIETMap π hind.1.nonneg hℓ_sum) antisymCocycleUnit)
      (unitIntervalMeasure.prod Measure.count) := by
  have hpos_start : ∀ k, IsPositiveRauzyPath (rauzyVeechPermIter (n k - γ.length) π ℓ) γ := by
    intro k; set m := n k - γ.length
    have hne_shift : ∀ r < γ.length,
        rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (topRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) ≠
          rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (botRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) := fun r _ ↦ by
      have hit := rauzyVeechIter_add m r π ℓ
      have hp : rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechPermIter (m + r) π ℓ := (congrArg Prod.fst hit).symm
      have hl : rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechLenIter (m + r) π ℓ := (congrArg Prod.snd hit).symm
      rw [hp, hl]; exact hind.2 (m + r)
    have hfp := (fvPathPerm_and_mat_rvOrbitWord hne_shift).1
    rw [hword k] at hfp
    have hend : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
        (rauzyVeechLenIter m π ℓ) = π := by
      have hp : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
          (rauzyVeechLenIter m π ℓ) = rauzyVeechPermIter (m + γ.length) π ℓ :=
        (congrArg Prod.fst (rauzyVeechIter_add m γ.length π ℓ)).symm
      rw [hp, Nat.sub_add_cancel (hgn k), hperm k]
    rw [hend] at hfp
    rw [fvPathPerm_injective γ (hfp.trans hloop.symm)]; exact hpos
  exact ergodic_skewProduct_antisym_of_odd_renorm hπ hd_odd hd3 hℓ_sum hind herg havoid htend γ n
    hn_mono hgn hperm hodd hpos_start hword hproj_eq

end Ergodicity

end Papers.arxiv_2304_01868

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Foghem, "Banach-Saks Theorem for $L^1$
   revisited", arXiv:2311.07319, https://arxiv.org/abs/2311.07319. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07319.Truncation

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Main Theorems: Uniform Weak Banach--Saks and Szlenk's Theorem in `L¹`

This module establishes the main results of Guy Foghem's *Banach-Saks Theorem for $L^1$ revisited*
(`arXiv:2311.07319`, Theorems `\label{thm:uniform-weak-banach-saks}` and
`\label{thm:banach-saks-l1}`) for `Lp ℝ 1 μ` over an arbitrary measure space `(α, μ)`.

## Proof overview

Given a sequence `(uₙ)` converging weakly to `y` in `Lp ℝ 1 μ`:
1. Translating `zₙ := uₙ - y` reduces to a weakly null, norm-bounded sequence `(zₙ)`.
2. Iteratively applying `eps_uniform_cesaro_exists` with tolerances `εᵢ = 1 / (i + 1)` constructs
   a nested tower of strictly increasing subsequences `φᵢ` with transition maps `ψ_{a,b}`
   (`φ_b = φ_a ∘ ψ_{a,b}` for `a ≤ b`).
3. Passing to the diagonal subsequence `diag(j) := φ_j(j)` and reindexing tails beyond index `l`
   via `θ*(k) := ψ_{l, θ(l + k)}(θ(l + k))` yields uniform Cesàro convergence to `y` over all
   strictly increasing reindexings `θ : ℕ → ℕ` (`l1_uniform_weak_banach_saks`), and in particular
   Szlenk's weak Banach--Saks property (`l1_weak_banach_saks`).

## Main declarations

* `Papers.arxiv_2311_07319.l1_uniform_weak_banach_saks`: `Lp ℝ 1 μ` satisfies the uniform weak
  Banach--Saks property for every measure space `(α, μ)`.
* `Papers.arxiv_2311_07319.l1_weak_banach_saks`: `Lp ℝ 1 μ` satisfies the weak Banach--Saks
  property for every measure space `(α, μ)`.

## Source correspondence

* Section 1, Theorem (`\label{thm:banach-saks-l1}`, lines 180–184): `l1_weak_banach_saks`.
* Section 1 & Section 2, Theorem (`\label{thm:uniform-weak-banach-saks}`, lines 186–192 and
  343–433): `l1_uniform_weak_banach_saks`.
-/

public section

universe u

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2311_07319

/-- **Uniform weak Banach--Saks theorem for `L¹`** (Foghem, Theorem 1.2): for any measure space
`(α, μ)`, every weakly convergent sequence `(uₙ)` in `Lp ℝ 1 μ` admits a strictly increasing
subsequence `(u_{φ j})` whose Cesàro means converge strongly to the weak limit uniformly over
all further strictly increasing reindexings `θ : ℕ → ℕ`. -/
theorem l1_uniform_weak_banach_saks {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    HasUniformWeakBanachSaks (Lp ℝ 1 μ) := by
  rw [hasUniformWeakBanachSaks_iff,
    NormedSpace.hasUniformWeakBanachSaksProperty_iff_forall_strictMono]
  intro u y hu
  -- Shift to the weakly null sequence `z n := u n - y` and extract a uniform norm bound `r > 0`.
  let z : ℕ → Lp ℝ 1 μ := fun n ↦ u n - y
  have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (z n)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) 0)) := by
    have hsub : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n) - toWeakSpace ℝ (Lp ℝ 1 μ) y)
        atTop (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) y - toWeakSpace ℝ (Lp ℝ 1 μ) y)) :=
      hu.sub tendsto_const_nhds
    simpa [z, map_sub, sub_self] using hsub
  obtain ⟨r₀, hr₀⟩ := hz_weak.isBounded_range_of_toWeakSpace.exists_norm_le
  set r : ℝ := max r₀ 1
  have hr_pos : 0 < r := by positivity
  have hz_norm : ∀ n, ‖z n‖ ≤ r := fun n ↦ (hr₀ (z n) ⟨n, rfl⟩).trans (le_max_left _ _)
  -- Build a nested tower of subsequences `φ i` with uniform Cesàro error `< 1 / (i + 1)`.
  have hstep (i : ℕ) (p : { f : ℕ → ℕ // StrictMono f }) :
      ∃ (σ : ℕ → ℕ) (j₀ : ℕ), StrictMono σ ∧
        ∀ j ≥ j₀, ∀ θ : ℕ → ℕ, StrictMono θ →
          ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, z (p.1 (σ (θ k)))‖ < 1 / ((i : ℝ) + 1) :=
    eps_uniform_cesaro_exists (fun n ↦ z (p.1 n)) (hz_weak.comp p.2.tendsto_atTop)
      (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1))
  choose next_σ next_j₀ hnext_σ hnext_bound using hstep
  let seq : ℕ → { f : ℕ → ℕ // StrictMono f } :=
    Nat.rec ⟨id, strictMono_id⟩ fun i prev ↦
      ⟨prev.1 ∘ next_σ i prev, prev.2.comp (hnext_σ i prev)⟩
  let φ : ℕ → ℕ → ℕ := fun i ↦ (seq (i + 1)).1
  let σ : ℕ → ℕ → ℕ := fun i ↦ next_σ (i + 1) (seq (i + 1))
  let j₀ : ℕ → ℕ := fun i ↦ next_j₀ i (seq i)
  have hφ_mono (i : ℕ) : StrictMono (φ i) := (seq (i + 1)).2
  have hσ_mono (i : ℕ) : StrictMono (σ i) := hnext_σ (i + 1) (seq (i + 1))
  have hφ_succ (i : ℕ) : φ (i + 1) = φ i ∘ σ i := rfl
  have hφ_bound (i : ℕ) : ∀ j ≥ j₀ i, ∀ θ : ℕ → ℕ, StrictMono θ →
      ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, z (φ i (θ k))‖ < 1 / ((i : ℝ) + 1) :=
    hnext_bound i (seq i)
  -- Transition maps `ψ a b` satisfying `φ b = φ a ∘ ψ a b` for `a ≤ b`.
  let ψ : ℕ → ℕ → ℕ → ℕ := fun a ↦
    Nat.rec id fun b prev ↦ if a ≤ b then prev ∘ σ b else id
  have ψ_self (a : ℕ) : ψ a a = id := by
    cases a with
    | zero => rfl
    | succ b =>
      change (if b + 1 ≤ b then ψ (b + 1) b ∘ σ b else id) = id
      simp
  have ψ_succ_right {a b : ℕ} (hab : a ≤ b) : ψ a (b + 1) = ψ a b ∘ σ b := by
    change (if a ≤ b then ψ a b ∘ σ b else id) = ψ a b ∘ σ b
    exact ite_eq_left hab
  have hψ_mono {a b : ℕ} (hab : a ≤ b) : StrictMono (ψ a b) := by
    induction b, hab using Nat.le_induction with
    | base =>
      rw [ψ_self]
      exact strictMono_id
    | succ b hab' ih =>
      rw [ψ_succ_right hab']
      exact ih.comp (hσ_mono b)
  have hφ_comp {a b : ℕ} (hab : a ≤ b) : φ b = φ a ∘ ψ a b := by
    induction b, hab using Nat.le_induction with
    | base =>
      rw [ψ_self]
      rfl
    | succ b hab' ih =>
      rw [hφ_succ, ih, ψ_succ_right hab', Function.comp_assoc]
  have hψ_step_le {a b : ℕ} (hab : a ≤ b) (n : ℕ) : ψ a b n ≤ ψ a (b + 1) n := by
    rw [ψ_succ_right hab]
    exact (hψ_mono hab).monotone ((hσ_mono b).id_le n)
  have hψ_mono_mid {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) : ψ a b n ≤ ψ a c n := by
    induction c, hbc using Nat.le_induction with
    | base => exact le_rfl
    | succ c hbc' ih => exact ih.trans (hψ_step_le (hab.trans hbc') n)
  -- Diagonal subsequence `diag j := φ j j`.
  let diag : ℕ → ℕ := fun j ↦ φ j j
  have hdiag_mono : StrictMono diag := by
    intro i j hij
    dsimp only [diag]
    rw [hφ_comp hij.le]
    exact hφ_mono i (lt_of_le_of_lt ((hψ_mono hij.le).id_le i) (hψ_mono hij.le hij))
  refine ⟨diag, hdiag_mono, fun ε hε ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_nat_gt (2 / ε)
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hl_inv : 1 / ((l : ℝ) + 1) < ε / 2 := by
    have h1 : 2 / ε < (l : ℝ) := hl
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hl_pos]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (l : ℝ) * r / ε)
  refine ⟨max (l + j₀ l) (max N₀ 1), fun j hj θ hθ ↦ ?_⟩
  have hlj : l ≤ j := by
    have : l + j₀ l ≤ j := le_trans (le_max_left _ _) hj
    omega
  have hjl_ge : j₀ l ≤ j - l := by
    have : l + j₀ l ≤ j := le_trans (le_max_left _ _) hj
    omega
  have hj_pos : (0 : ℝ) < j := by
    have : 1 ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj)
    exact_mod_cast this
  have havg : (j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, u (diag (θ k))) - y =
      (j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, z (diag (θ k)) := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hj_pos.ne', one_smul]
  rw [havg, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  -- Reindex the tail `k ≥ l` inside the `l`-th subsequence `φ l`.
  let θ_star : ℕ → ℕ := fun k ↦ ψ l (θ (l + k)) (θ (l + k))
  have hθ_star_mono : StrictMono θ_star := by
    intro k₁ k₂ hk
    have hl_le₁ : l ≤ θ (l + k₁) := by
      have h1 : l + k₁ ≤ θ (l + k₁) := hθ.id_le (l + k₁)
      omega
    have hθ_le : θ (l + k₁) ≤ θ (l + k₂) := hθ.monotone (by omega)
    have hθ_lt : θ (l + k₁) < θ (l + k₂) := hθ (by omega)
    dsimp only [θ_star]
    exact lt_of_le_of_lt (hψ_mono_mid hl_le₁ hθ_le _) (hψ_mono (hl_le₁.trans hθ_le) hθ_lt)
  have hdiag_tail (k : ℕ) : diag (θ (l + k)) = φ l (θ_star k) := by
    have hl_le : l ≤ θ (l + k) := by
      have h1 : l + k ≤ θ (l + k) := hθ.id_le (l + k)
      omega
    dsimp only [diag, θ_star]
    exact congrFun (hφ_comp hl_le) (θ (l + k))
  have hhead_le : ‖∑ k ∈ Finset.range l, z (diag (θ k))‖ ≤ (l : ℝ) * r := by
    calc ‖∑ k ∈ Finset.range l, z (diag (θ k))‖
        ≤ ∑ k ∈ Finset.range l, ‖z (diag (θ k))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range l, r := by
          gcongr with k _
          exact hz_norm _
      _ = (l : ℝ) * r := by simp
  have htail_le : ‖∑ k ∈ Finset.Ico l j, z (diag (θ k))‖ ≤ (j : ℝ) * (ε / 2) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [hdiag_tail]
    by_cases hjl0 : j - l = 0
    · rw [hjl0]
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      positivity
    · have hjl_pos : (0 : ℝ) < (j - l : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hjl0)
      have hsub := hφ_bound l (j - l) hjl_ge θ_star hθ_star_mono
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast] at hsub
      have hmul : ‖∑ k ∈ Finset.range (j - l), z (φ l (θ_star k))‖ ≤
          ((j - l : ℕ) : ℝ) * (ε / 2) := by
        have hlt : ‖∑ k ∈ Finset.range (j - l), z (φ l (θ_star k))‖ <
            ((j - l : ℕ) : ℝ) * (1 / ((l : ℝ) + 1)) := by
          rwa [inv_mul_lt_iff₀ hjl_pos] at hsub
        exact hlt.le.trans (mul_le_mul_of_nonneg_left hl_inv.le hjl_pos.le)
      have hcast_le : ((j - l : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j l
      exact hmul.trans (mul_le_mul_of_nonneg_right hcast_le (by positivity))
  have hsum_le : ‖∑ k ∈ Finset.range j, z (diag (θ k))‖ ≤ (l : ℝ) * r + (j : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ hlj]
    exact (norm_add_le _ _).trans (add_le_add hhead_le htail_le)
  have hhead_div : ((l : ℝ) * r) / (j : ℝ) < ε / 2 := by
    have hjN₀ : N₀ ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hj)
    have h1 : 2 * (l : ℝ) * r / ε < (j : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hjN₀)
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hj_pos]
    linarith
  calc (j : ℝ)⁻¹ * ‖∑ k ∈ Finset.range j, z (diag (θ k))‖
      ≤ (j : ℝ)⁻¹ * ((l : ℝ) * r + (j : ℝ) * (ε / 2)) := by gcongr
    _ = ((l : ℝ) * r) / (j : ℝ) + ε / 2 := by field_simp [hj_pos.ne']
    _ < ε := by linarith

/-- **Weak Banach--Saks theorem for `L¹`** (Szlenk / Foghem, Theorem 1.1): for any measure space
`(α, μ)`, the Lebesgue space `Lp ℝ 1 μ` satisfies the weak Banach--Saks property. -/
theorem l1_weak_banach_saks {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    HasWeakBanachSaks (Lp ℝ 1 μ) :=
  (l1_uniform_weak_banach_saks μ).hasWeakBanachSaks

end Papers.arxiv_2311_07319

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

public import Papers.arxiv_2304_01868.Defs

import Papers.arxiv_2304_01868.SymmetricIET

/-!
# Case A (Odd Alphabet Size `d ≥ 3`): Rigidity Claims A1–A4 and Midpoint Vanishing

Formalizes Claims A1–A4 and the midpoint Birkhoff-sum vanishing in Section 7, Case A (odd alphabet
size `d = Fintype.card 𝒜 ≥ 3`) of Przemysław Berk and Frank Trujillo, *"On the ergodicity of
infinite antisymmetric extensions of symmetric IETs"* (`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*,
2025), under standard Lean axioms.

## Main declarations

- `symmPartner`, `oddRigidityTime`: symmetric partner `π₁⁻¹(π₀(α))` and repaired rigidity time
  (`h^n_α` when `symmPartner π α = α`, else `h^n_α + h^n_{symmPartner π α}`).
- `claimA1_abs_sub_lt`: Claim A1 (`|λ^n_β - λ^n_{β'}| < λ^n_α / (40 d²)` inside `simplexSetOdd 𝒜`).
- `claimA2_proj_close_to_center`, `claimA2_half_close_to_center`: Claim A2
  (`|T^j(c^n_α) - 1/2| < λ^n_α / 10`).
- `claimA3_rigidity_interval`: Claim A3 (translation and inclusion action of `T^{±h}` on
  `(c^n_α - 2 λ^n_α / 5, c^n_α + 2 λ^n_α / 5)`).
- `claimA4_birkhoffSum_sub_half`: Claim A4 (`S_h f(x) - S_h f(1/2) = f(T^i x)`).
- `birkhoffSum_antisymCocycle_oddRigidityTime_half_eq_zero`: `S_h f(1/2) = 0`.

## Source correspondence & formalization notes

Corresponds to `one-half_v6_essential_one.tex`, Section 7, Case A
(lines 745–960, 998–1003). Line 797 defines `h_k := h^{n_k}_α + h^{n_k}_{ᾱ}` uniformly, which
traverses the `α`-tower twice when `ᾱ = α` (middle symbol), invalidating Claim A4 and
`S_{h_k} f(1/2) = 0`; using `oddRigidityTime` repairs this. See `## Formalization Notes` in
`Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Function Set

/-! ### 1. Symmetric Partner, Repaired Rigidity Time, and Algebraic Helpers -/

section SymmPartner

variable {𝒜 : Type*} [Fintype 𝒜]

/-- The symmetric partner `ᾱ = π₁⁻¹(π₀(α))` of `α : 𝒜` under a permutation pair `π`. For a
symmetric `π`, `(π.top (symmPartner π α) : ℕ) + (π.top α : ℕ) + 1 = Fintype.card 𝒜`. -/
def symmPartner (π : PermPair 𝒜) (α : 𝒜) : 𝒜 :=
  π.bot.symm (π.top α)

lemma symmPartner_def (π : PermPair 𝒜) (α : 𝒜) :
    symmPartner π α = π.bot.symm (π.top α) := by rfl

theorem IsSymmetricPermPair.top_symmPartner {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (α : 𝒜) :
    π.top (symmPartner π α) = Fin.rev (π.top α) := by
  rw [symmPartner_def, hπ.top_bot_symm]

theorem IsSymmetricPermPair.coe_top_symmPartner {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (α : 𝒜) :
    (π.top (symmPartner π α) : ℕ) + (π.top α : ℕ) + 1 = Fintype.card 𝒜 := by
  rw [hπ.top_symmPartner, Fin.val_rev]; have := (π.top α).isLt; omega

theorem IsSymmetricPermPair.symmPartner_involutive {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (α : 𝒜) :
    symmPartner π (symmPartner π α) = α := by
  apply π.top.injective; rw [hπ.top_symmPartner, hπ.top_symmPartner, Fin.rev_rev]

theorem IsSymmetricPermPair.symmPartner_eq_self_iff {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {α : 𝒜} :
    symmPartner π α = α ↔ 2 * (π.top α : ℕ) + 1 = Fintype.card 𝒜 := by
  constructor
  · intro heq; have hsum := hπ.coe_top_symmPartner α; rw [heq] at hsum; omega
  · intro h2; apply π.top.injective; apply Fin.ext; rw [hπ.top_symmPartner, Fin.val_rev]; omega

/-- Repaired rigidity time `h_n` in Case A (odd `d ≥ 3`): equals `h^n_α` when `symmPartner π α = α`
(the middle symbol) and `h^n_α + h^n_{symmPartner π α}` when `symmPartner π α ≠ α`. -/
noncomputable def oddRigidityTime [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    (α : 𝒜) : ℕ :=
  let := Classical.propDecidable
  if symmPartner π α = α then rauzyTowerHeightIter π ℓ n α
  else rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (symmPartner π α)

lemma oddRigidityTime_def [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) :
    oddRigidityTime π ℓ n α =
      (let := Classical.propDecidable
       if symmPartner π α = α then rauzyTowerHeightIter π ℓ n α
       else rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (symmPartner π α)) := by
  rfl

lemma oddRigidityTime_of_eq [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) {α : 𝒜}
    (heq : symmPartner π α = α) :
    oddRigidityTime π ℓ n α = rauzyTowerHeightIter π ℓ n α := by
  classical
  rw [oddRigidityTime_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd heq h

lemma oddRigidityTime_of_ne [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) {α : 𝒜}
    (hne : symmPartner π α ≠ α) :
    oddRigidityTime π ℓ n α =
      rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (symmPartner π α) := by
  classical
  rw [oddRigidityTime_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

theorem rauzyTowerHeightIter_le_oddRigidityTime [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ)
    (n : ℕ) (α : 𝒜) :
    rauzyTowerHeightIter π ℓ n α ≤ oddRigidityTime π ℓ n α := by
  by_cases h : symmPartner π α = α
  · rw [oddRigidityTime_of_eq π ℓ n h]
  · rw [oddRigidityTime_of_ne π ℓ n h]; exact Nat.le_add_right _ _

private lemma hind_ne [Nonempty 𝒜] {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    ∀ k < n, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) := fun k _ ↦ hind.2 k

lemma iterate_ietMap_zpow_neg {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (k : ℕ) (x : ℝ) :
    (ietMap π ℓ)^[k] ((ietRealPerm π hℓ ^ (-(k : ℤ))) x) = x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, Equiv.Perm.coe_one, id_eq]

lemma zpow_neg_iterate_ietMap {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (k : ℕ) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(k : ℤ))) ((ietMap π ℓ)^[k] x) = x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
    zpow_zero, Equiv.Perm.coe_one, id_eq]

lemma zpow_neg_iterate_of_le (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {i j : ℕ} (hij : i ≤ j) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] x) = (ietMap π ℓ)^[j - i] x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← ietRealPerm_zpow_natCast π hℓ,
    ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; omega

lemma zpow_neg_iterate_of_gt (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {i j h : ℕ} (hij : j < i) (hi : i < h) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] x) =
      (ietMap π ℓ)^[h - (i - j)] ((ietRealPerm π hℓ ^ (-(h : ℤ))) x) := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← ietRealPerm_zpow_natCast π hℓ,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]; congr 2; omega

private lemma image_Ico_of_eq_add {f : ℝ → ℝ} {l r δ : ℝ} (h : ∀ x ∈ Ico l r, f x = x + δ) :
    f '' Ico l r = Ico (l + δ) (r + δ) :=
  Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun y hy ↦ ⟨y - δ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by
      rw [h _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring⟩

lemma image_Ioo_of_eq_add {f : ℝ → ℝ} {l r δ : ℝ} (h : ∀ x ∈ Ioo l r, f x = x + δ) :
    f '' Ioo l r = Ioo (l + δ) (r + δ) :=
  Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun y hy ↦ ⟨y - δ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by
      rw [h _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring⟩

private lemma sum_range_cyclic_shift {G : Type*} [AddCommMonoid G] {N k : ℕ} (hk : k ≤ N)
    (f g : ℕ → G) :
    (∑ r ∈ Finset.range (N - k), g (r + k)) + (∑ r ∈ Finset.range k, f r) =
      ∑ m ∈ Finset.range N, if m < k then f m else g m := by
  have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm])
    (Finset.sum_nbij (· + k)
      (fun r hr ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ ⟨m - k,
        by simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_Ico] at hm; dsimp only; omega⟩)
      (fun r _ ↦ by simp [show ¬ r + k < k by omega]))

end SymmPartner

/-! ### 2. Claim A1: Pairwise Length Proximity -/

section ClaimA1

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma len_eq_total_mul_rvProj {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (β : 𝒜) :
    v β = ietTotalLength v * rvProj v β := by
  rw [rvProj_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hv.ietTotalLength_pos.ne', one_mul]

/-- Claim A1 on any positive length vector `v` with `rvProj v ∈ simplexSetOdd 𝒜`: for all
`α, β, β' : 𝒜`, `|v β - v β'| < v α / (40 * d²)`. -/
theorem abs_sub_lt_of_rvProj_mem_simplexSetOdd (hd3 : 3 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ}
    (hv : IsPosLengthVec v) (hmem : rvProj v ∈ simplexSetOdd 𝒜) (α β β' : 𝒜) :
    |v β - v β'| < v α / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) := by
  have hL := hv.ietTotalLength_pos; set d : ℝ := (Fintype.card 𝒜 : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd3
  have hd_pos : 0 < d := by linarith
  have hbox := mem_openBoxOdd_iff.mp (mem_simplexSetOdd_iff.mp hmem).1
  obtain ⟨hα_lo, _⟩ := hbox α; obtain ⟨hβ_lo, hβ_hi⟩ := hbox β; obtain ⟨hβ'_lo, hβ'_hi⟩ := hbox β'
  have h50 : 2 * (1 / (100 * d ^ 3)) = 1 / (50 * d ^ 3) := by ring
  have hdiff_u : |rvProj v β - rvProj v β'| < 1 / (50 * d ^ 3) := by
    rw [abs_lt]; dsimp only [d] at h50 ⊢; exact ⟨by linarith, by linarith⟩
  have hu_bound : 1 / (50 * d ^ 3) < rvProj v α / (40 * d ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 40 * d ^ 2),
      show 1 / (50 * d ^ 3) * (40 * d ^ 2) = 4 / (5 * d) by field_simp [hd_pos.ne']; ring]
    have hgap : 4 / (5 * d) ≤ 1 / d - 1 / (100 * d ^ 3) := by
      rw [← sub_nonneg, show 1 / d - 1 / (100 * d ^ 3) - 4 / (5 * d) =
        (20 * d ^ 2 - 1) / (100 * d ^ 3) by field_simp [hd_pos.ne']; ring]
      exact div_nonneg (by nlinarith) (by positivity)
    dsimp only [d] at hgap ⊢; linarith
  have hscale : |v β - v β'| = ietTotalLength v * |rvProj v β - rvProj v β'| := by
    rw [len_eq_total_mul_rvProj hv β, len_eq_total_mul_rvProj hv β', ← mul_sub, abs_mul,
      abs_of_pos hL]
  rw [hscale, len_eq_total_mul_rvProj hv α, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (hdiff_u.trans hu_bound) hL

/-- **Claim A1**: if `rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜`, then for all
`α, β, β' : 𝒜`, `|λ^n_β - λ^n_{β'}| < λ^n_α / (40 * d²)`. -/
theorem claimA1_abs_sub_lt {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) (α β β' : 𝒜) :
    |rauzyVeechLenIter n π ℓ β - rauzyVeechLenIter n π ℓ β'| <
      rauzyVeechLenIter n π ℓ α / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) :=
  abs_sub_lt_of_rvProj_mem_simplexSetOdd hd3
    (hind.isPosLengthVec (hπ.isIrreduciblePermPair (by omega)) (by omega) n) hodd α β β'

private lemma len_lt_forty_div_thirtynine_mul (hd3 : 3 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ}
    (hv : IsPosLengthVec v) (hmem : rvProj v ∈ simplexSetOdd 𝒜) (α β : 𝒜) :
    v α < (40 / 39 : ℝ) * v β := by
  have hA1 := (abs_lt.mp (abs_sub_lt_of_rvProj_mem_simplexSetOdd hd3 hv hmem β α β)).2
  have hd_ge3 : (3 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast hd3
  have h2 : v β / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) ≤ v β / 360 :=
    div_le_div_of_nonneg_left (hv.nonneg β) (by norm_num) (by nlinarith)
  linarith [hv.pos β]

end ClaimA1

/-! ### 3. Center Reflection Estimate and Claim A2 -/

section ClaimA2

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma ietCenter_mem_Ioo_top (π : PermPair 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (α : 𝒜) :
    ietCenter π v α ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) := by
  rw [mem_Ioo, ietCenter_eq_left_add_half, ietTopRight_eq_add]
  exact ⟨by linarith [hv.pos α], by linarith [hv.pos α]⟩

private lemma ietMap_ietCenter_eq_sub {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (α : 𝒜) :
    ietMap π v (ietCenter π v α) = ietTotalLength v - ietCenter π v α := by
  have hinv := hπ.intervalInvolution_ietMap_of_mem_Ioo hv.nonneg (ietCenter_mem_Ioo_top π hv α)
  rw [intervalInvolution_apply] at hinv; linarith

private lemma total_sub_ietTopLeft_eq (π : PermPair 𝒜) (v : 𝒜 → ℝ) (α : 𝒜) :
    ietTotalLength v - ietTopLeft π v α = ∑ β with π.top α ≤ π.top β, v β := by
  rw [ietTotalLength_apply, ietTopLeft_def]
  have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun β ↦ π.top β < π.top α) v).symm
  rw [show Finset.univ.filter (fun β ↦ ¬ π.top β < π.top α) =
    Finset.univ.filter (fun β ↦ π.top α ≤ π.top β) by ext β; simp [not_lt]] at h; linarith

private lemma total_sub_ietTopRight_eq (π : PermPair 𝒜) (v : 𝒜 → ℝ) (α : 𝒜) :
    ietTotalLength v - ietTopRight π v α = ∑ β with π.top α < π.top β, v β := by
  rw [ietTotalLength_apply, ietTopRight_def]
  have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun β ↦ π.top β ≤ π.top α) v).symm
  rw [show Finset.univ.filter (fun β ↦ ¬ π.top β ≤ π.top α) =
    Finset.univ.filter (fun β ↦ π.top α < π.top β) by ext β; simp [not_le]] at h; linarith

private lemma ietTopRight_symmPartner_eq_sum {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (v : 𝒜 → ℝ) (α : 𝒜) :
    ietTopRight π v (symmPartner π α) = ∑ β with π.top α ≤ π.top β, v (symmPartner π β) := by
  rw [ietTopRight_def]
  refine Finset.sum_equiv
    ⟨symmPartner π, symmPartner π, hπ.symmPartner_involutive, hπ.symmPartner_involutive⟩
    (fun β ↦ ?_) (fun β _ ↦ by simp [hπ.symmPartner_involutive])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk, hπ.top_symmPartner]
  rw [← Fin.rev_le_rev, Fin.rev_rev]

private lemma ietTopLeft_symmPartner_eq_sum {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (v : 𝒜 → ℝ) (α : 𝒜) :
    ietTopLeft π v (symmPartner π α) = ∑ β with π.top α < π.top β, v (symmPartner π β) := by
  rw [ietTopLeft_def]
  refine Finset.sum_equiv
    ⟨symmPartner π, symmPartner π, hπ.symmPartner_involutive, hπ.symmPartner_involutive⟩
    (fun β ↦ ?_) (fun β _ ↦ by simp [hπ.symmPartner_involutive])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk, hπ.top_symmPartner]
  rw [← Fin.rev_lt_rev, Fin.rev_rev]

/-- Master center-reflection bound: for a symmetric `π` with `3 ≤ d` and any positive `v` with
`rvProj v ∈ simplexSetOdd 𝒜`, `|T_v(c_α) - c_{symmPartner π α}| < v γ / 40` for all `α, γ : 𝒜`. -/
theorem abs_ietMap_ietCenter_sub_symmPartner_lt [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd3 : 3 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hmem : rvProj v ∈ simplexSetOdd 𝒜) (α γ : 𝒜) :
    |ietMap π v (ietCenter π v α) - ietCenter π v (symmPartner π α)| < v γ / 40 := by
  rw [ietMap_ietCenter_eq_sub hπ hv α]
  set S₁ : Finset 𝒜 := Finset.univ.filter (fun β : 𝒜 ↦ π.top α ≤ π.top β)
  set S₂ : Finset 𝒜 := Finset.univ.filter (fun β : 𝒜 ↦ π.top α < π.top β)
  have hdiff : ietTotalLength v - ietCenter π v α - ietCenter π v (symmPartner π α) =
      ((∑ β ∈ S₁, (v β - v (symmPartner π β))) + ∑ β ∈ S₂, (v β - v (symmPartner π β))) / 2 := by
    have hL : ietTotalLength v - ietTopLeft π v α - ietTopRight π v (symmPartner π α) =
        ∑ β ∈ S₁, (v β - v (symmPartner π β)) := by
      rw [total_sub_ietTopLeft_eq, ietTopRight_symmPartner_eq_sum hπ, Finset.sum_sub_distrib]
    have hR : ietTotalLength v - ietTopRight π v α - ietTopLeft π v (symmPartner π α) =
        ∑ β ∈ S₂, (v β - v (symmPartner π β)) := by
      rw [total_sub_ietTopRight_eq, ietTopLeft_symmPartner_eq_sum hπ, Finset.sum_sub_distrib]
    rw [← hL, ← hR, ietCenter_def, ietCenter_def]; ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set d : ℝ := (Fintype.card 𝒜 : ℝ); set B : ℝ := v γ / (40 * d ^ 2)
  have hd_ge3 : (3 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd3
  have hd_pos : 0 < d := by linarith
  have hB_pos : 0 < B := by have := hv.pos γ; positivity
  have h1 : |∑ β ∈ S₁, (v β - v (symmPartner π β))| < d * B :=
    ((Finset.abs_sum_le_sum_abs _ _).trans_lt <| (Finset.sum_lt_sum_of_nonempty ⟨α, by simp [S₁]⟩
      fun β _ ↦ abs_sub_lt_of_rvProj_mem_simplexSetOdd hd3 hv hmem γ β (symmPartner π β)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans_le <|
      mul_le_mul_of_nonneg_right (by dsimp only [d]; exact_mod_cast S₁.card_le_univ) hB_pos.le
  have h2 : |∑ β ∈ S₂, (v β - v (symmPartner π β))| ≤ d * B :=
    ((Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun β _ ↦
      (abs_sub_lt_of_rvProj_mem_simplexSetOdd hd3 hv hmem γ β (symmPartner π β)).le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans <|
      mul_le_mul_of_nonneg_right (by dsimp only [d]; exact_mod_cast S₂.card_le_univ) hB_pos.le
  have hfinal : (2 * d * B) / 2 ≤ v γ / 40 := by
    rw [show (2 * d * B) / 2 = v γ / (40 * d) by dsimp only [B]; field_simp [hd_pos.ne']]
    exact div_le_div_of_nonneg_left (hv.nonneg γ) (by norm_num) (by linarith)
  linarith [abs_add_le (∑ β ∈ S₁, (v β - v (symmPartner π β)))
    (∑ β ∈ S₂, (v β - v (symmPartner π β)))]

private lemma card_filter_top_lt (π : PermPair 𝒜) (α : 𝒜) :
    (Finset.univ.filter (fun β : 𝒜 ↦ π.top β < π.top α)).card = (π.top α : ℕ) := by
  rw [← Finset.card_range (π.top α : ℕ)]
  refine Finset.card_nbij (fun β ↦ (π.top β : ℕ)) (fun β hβ ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hβ ⊢; exact hβ)
    (fun _ _ _ _ h ↦ π.top.injective (Fin.ext h)) (fun k hk ↦ ?_)
  simp only [Finset.mem_coe, Finset.mem_range] at hk
  exact ⟨π.top.symm ⟨k, lt_trans hk (π.top α).isLt⟩, by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply]
    exact Fin.lt_def.mpr hk, by simp⟩

private lemma card_filter_top_le (π : PermPair 𝒜) (α : 𝒜) :
    (Finset.univ.filter (fun β : 𝒜 ↦ π.top β ≤ π.top α)).card = (π.top α : ℕ) + 1 := by
  classical
  have hins : Finset.univ.filter (fun β : 𝒜 ↦ π.top β ≤ π.top α) =
      insert α (Finset.univ.filter (fun β : 𝒜 ↦ π.top β < π.top α)) := by
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr (fun e ↦ Or.inl (π.top.injective e)),
      fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  rw [hins, Finset.card_insert_of_notMem (by simp), card_filter_top_lt]

private lemma symmPartner_eq_self_of_half_total_mem [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hmem : rvProj v ∈ simplexSetOdd 𝒜) {α : 𝒜}
    (hhalf : ietTotalLength v / 2 ∈ ietTopSubinterval π v α) :
    symmPartner π α = α := by
  obtain ⟨m, hm⟩ := hd_odd; set d : ℝ := (Fintype.card 𝒜 : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd3
  have hd_pos : 0 < d := by linarith
  have hcast : d = 2 * (m : ℝ) + 1 := by dsimp only [d]; exact_mod_cast hm
  have hL := hv.ietTotalLength_pos
  have hbox := mem_openBoxOdd_iff.mp (mem_simplexSetOdd_iff.mp hmem).1
  rw [mem_ietTopSubinterval_iff] at hhalf
  have hk_eq : (π.top α : ℕ) = m := by
    rcases lt_trichotomy (π.top α : ℕ) m with hlt | heq | hgt
    · exfalso
      have hcard_le : ((Finset.univ.filter (fun β ↦ π.top β ≤ π.top α)).card : ℝ) ≤ m := by
        rw [card_filter_top_le]; exact_mod_cast Nat.succ_le_of_lt hlt
      have hsum_u : ∑ β with π.top β ≤ π.top α, rvProj v β <
          (m : ℝ) * (1 / d + 1 / (100 * d ^ 3)) :=
        (Finset.sum_lt_sum_of_nonempty ⟨α, by simp⟩ fun β _ ↦ (hbox β).2).trans_le <| by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have hlt_half : (m : ℝ) * (1 / d + 1 / (100 * d ^ 3)) < 1 / 2 := by
        rw [show (m : ℝ) = (d - 1) / 2 by linarith, ← sub_pos,
          show 1 / 2 - (d - 1) / 2 * (1 / d + 1 / (100 * d ^ 3)) =
            (100 * d ^ 2 - d + 1) / (200 * d ^ 3) by field_simp [hd_pos.ne']; ring]
        exact div_pos (by nlinarith) (by positivity)
      have hR_lt : ietTopRight π v α < ietTotalLength v / 2 := by
        rw [show ietTopRight π v α = ietTotalLength v * ∑ β with π.top β ≤ π.top α, rvProj v β by
          rw [ietTopRight_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ len_eq_total_mul_rvProj hv β, div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left (hsum_u.trans hlt_half) hL
      linarith [hhalf.2]
    · exact heq
    · exfalso
      have hcard_ge :
          (m : ℝ) + 1 ≤ ((Finset.univ.filter (fun β ↦ π.top β < π.top α)).card : ℝ) := by
        rw [card_filter_top_lt]; exact_mod_cast Nat.succ_le_of_lt hgt
      have hne : (Finset.univ.filter (fun β ↦ π.top β < π.top α)).Nonempty :=
        Finset.card_pos.mp (by rw [card_filter_top_lt]; omega)
      have hlb_pos : 0 < 1 / d - 1 / (100 * d ^ 3) := by
        rw [show 1 / d - 1 / (100 * d ^ 3) = (100 * d ^ 2 - 1) / (100 * d ^ 3) by
          field_simp [hd_pos.ne']]
        exact div_pos (by nlinarith) (by positivity)
      have hsum_u : ((m : ℝ) + 1) * (1 / d - 1 / (100 * d ^ 3)) <
          ∑ β with π.top β < π.top α, rvProj v β :=
        (mul_le_mul_of_nonneg_right hcard_ge hlb_pos.le).trans_lt <| by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_lt_sum_of_nonempty hne fun β _ ↦ (hbox β).1
      have hgt_half : 1 / 2 < ((m : ℝ) + 1) * (1 / d - 1 / (100 * d ^ 3)) := by
        rw [show (m : ℝ) + 1 = (d + 1) / 2 by linarith, ← sub_pos,
          show (d + 1) / 2 * (1 / d - 1 / (100 * d ^ 3)) - 1 / 2 =
            (100 * d ^ 2 - d - 1) / (200 * d ^ 3) by field_simp [hd_pos.ne']; ring]
        exact div_pos (by nlinarith) (by positivity)
      have hL_gt : ietTotalLength v / 2 < ietTopLeft π v α := by
        rw [show ietTopLeft π v α = ietTotalLength v * ∑ β with π.top β < π.top α, rvProj v β by
          rw [ietTopLeft_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ len_eq_total_mul_rvProj hv β, div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left (hgt_half.trans hsum_u) hL
      linarith [hhalf.1]
  exact hπ.symmPartner_eq_self_iff.mpr (by omega)

/-- **Claim A2 (base-projection form)**: if `1/2` lies in level `j < h^n_α` of the `α`-tower and
projects into `Set.range (rvCenter n π ℓ) ∪ {L_n / 2}`, then
`|rauzyProj π ℓ n (1 / 2) - rvCenter n π ℓ α| < λ^n_α / 10`. -/
theorem claimA2_proj_close_to_center [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    |rauzyProj π ℓ n (1 / 2) - rvCenter n π ℓ α| < rauzyVeechLenIter n π ℓ α / 10 := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  have hp_mem : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α := by
    have h := (rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) hj (by rwa [hperm])).1
    rwa [hperm] at h
  have hcenter_eq : ∀ β : 𝒜, rvCenter n π ℓ β = ietCenter π (rauzyVeechLenIter n π ℓ) β :=
    fun β ↦ by rw [rvCenter_def, hperm]
  rcases hhalf_proj with ⟨β, hβ⟩ | hmid
  · have hβα : β = α := by
      by_contra hne_β
      exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne_β)
        (hcenter_eq β ▸ ietCenter_mem_ietTopSubinterval π hℓn β) (hβ.symm ▸ hp_mem)
    rw [← hβ, hβα, sub_self, abs_zero]; linarith [hℓn.pos α]
  · rw [mem_singleton_iff] at hmid; rw [hmid] at hp_mem ⊢
    have hsymm := symmPartner_eq_self_of_half_total_mem hπ hd_odd hd3 hℓn hodd hp_mem
    have hbd := abs_ietMap_ietCenter_sub_symmPartner_lt hπ hd3 hℓn hodd α α
    rw [ietMap_ietCenter_eq_sub hπ hℓn α, hsymm] at hbd
    rw [hcenter_eq α, show |ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 -
        ietCenter π (rauzyVeechLenIter n π ℓ) α| =
      |ietTotalLength (rauzyVeechLenIter n π ℓ) - ietCenter π (rauzyVeechLenIter n π ℓ) α -
        ietCenter π (rauzyVeechLenIter n π ℓ) α| / 2 by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_div]; congr 1; ring]
    linarith [hℓn.pos α]

/-- **Claim A2**: if `1/2` lies in level `j < h^n_α` of the `α`-tower and projects into
`Set.range (rvCenter n π ℓ) ∪ {L_n / 2}`, then
`|(ietMap π ℓ)^[j] (rvCenter n π ℓ α) - 1 / 2| < λ^n_α / 10`. -/
theorem claimA2_half_close_to_center [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    |(ietMap π ℓ)^[j] (rvCenter n π ℓ α) - 1 / 2| < rauzyVeechLenIter n π ℓ α / 10 := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  obtain ⟨hp_mem, _, hp_it⟩ := rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd2 hind.1
    (hind_ne hind n) hj (by rwa [hperm])
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
    (hind_ne hind n) α hj
  have hc_mem : rvCenter n π ℓ α ∈
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) α := by
    rw [rvCenter_def, hperm]; exact ietCenter_mem_ietTopSubinterval π hℓn α
  have h1 := hδ _ hc_mem; have h2 := hδ _ hp_mem
  rw [show (ietMap π ℓ)^[j] (rvCenter n π ℓ α) - 1 / 2 =
      rvCenter n π ℓ α - rauzyProj π ℓ n (1 / 2) by linarith, abs_sub_comm]
  exact claimA2_proj_close_to_center hπ hd_odd hd3 hind hperm hodd hj hhalf_lvl hhalf_proj

end ClaimA2

/-! ### 4. Claim A3: Rigidity Interval and Translation Action -/

section ClaimA3

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- **Claim A3**: on `J = (c^n_α - 2 λ^n_α / 5, c^n_α + 2 λ^n_α / 5)` with
`h = oddRigidityTime π ℓ n α`, both `T_n` and `T_n⁻¹` map `J` into the open
`symmPartner π α`-subinterval, and `T^h` and `T^{-h}` act on `J` as translations by `±δ_h` with
`|δ_h| < λ^n_α / 20`, sending `J` back into the open `α`-subinterval and sending `T_n⁻¹ ∘ T^h` into
the open `symmPartner π α`-subinterval. -/
theorem claimA3_rigidity_interval {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) (α : 𝒜) :
    let ℓn := rauzyVeechLenIter n π ℓ
    let α' := symmPartner π α
    let J := Ioo (rvCenter n π ℓ α - 2 * ℓn α / 5) (rvCenter n π ℓ α + 2 * ℓn α / 5)
    let h := oddRigidityTime π ℓ n α
    let e := ietRealPerm π hind.1.nonneg
    (J ⊆ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α)) ∧
    (∀ z ∈ J, ietMap π ℓn z ∈ Ioo (ietTopLeft π ℓn α') (ietTopRight π ℓn α')) ∧
    (∀ z ∈ J, ietMap π.swap ℓn z ∈ Ioo (ietTopLeft π ℓn α') (ietTopRight π ℓn α') ∧
      (e ^ (-(rauzyTowerHeightIter π ℓ n α' : ℤ))) z = ietMap π.swap ℓn z) ∧
    (∃ δh : ℝ, |δh| < ℓn α / 20 ∧
      ∀ z ∈ J,
        (ietMap π ℓ)^[h] z = z + δh ∧
        (e ^ (-(h : ℤ))) z = z - δh ∧
        (ietMap π ℓ)^[h] z ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) ∧
        (e ^ (-(h : ℤ))) z ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) ∧
        ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) ∈
          Ioo (ietTopLeft π ℓn α') (ietTopRight π ℓn α') ∧
        ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) - ietMap π.swap ℓn z = δh ∧
        (symmPartner π α = α → (ietMap π ℓ)^[h] z = ietMap π ℓn z) ∧
        (symmPartner π α ≠ α → (ietMap π ℓ)^[h] z = ietMap π ℓn (ietMap π ℓn z))) := by
  intro ℓn α' J h e
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  have hc_α : rvCenter n π ℓ α = ietCenter π ℓn α := by rw [rvCenter_def, hperm]
  have hpos_α := hℓn.pos α
  have hratio := len_lt_forty_div_thirtynine_mul hd3 hℓn hodd α α'
  have hbd_fwd := abs_ietMap_ietCenter_sub_symmPartner_lt hπ hd3 hℓn hodd α α
  have hbd_bwd : |ietMap π ℓn (ietCenter π ℓn α') - ietCenter π ℓn α| < ℓn α / 40 := by
    have h1 := abs_ietMap_ietCenter_sub_symmPartner_lt hπ hd3 hℓn hodd α' α
    rwa [hπ.symmPartner_involutive α] at h1
  have hτ_α := ietMap_of_mem_ietTopSubinterval hℓn.nonneg (ietCenter_mem_ietTopSubinterval π hℓn α)
  have hτ_α' := ietMap_of_mem_ietTopSubinterval hℓn.nonneg
    (ietCenter_mem_ietTopSubinterval π hℓn α')
  have hIoo : ∀ (β : 𝒜) (w : ℝ), |w - ietCenter π ℓn β| < ℓn β / 2 →
      w ∈ Ioo (ietTopLeft π ℓn β) (ietTopRight π ℓn β) := fun β w hw ↦ by
    rw [abs_lt] at hw
    have hl := ietCenter_eq_left_add_half π ℓn β; have hr := ietCenter_eq_right_sub_half π ℓn β
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hJ_dist : ∀ z ∈ J, |z - ietCenter π ℓn α| < 2 * ℓn α / 5 := fun z hz ↦ by
    rw [mem_Ioo, hc_α] at hz; rw [abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hJ_sub : J ⊆ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) := fun z hz ↦
    hIoo α z ((hJ_dist z hz).trans (by linarith))
  have hret : ∀ (β : 𝒜) {y : ℝ}, y ∈ ietTopSubinterval π ℓn β →
      (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] y = ietMap π ℓn y := fun β y hy ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) (β := β) (by rw [hperm]; exact hy)
    rwa [hperm] at h1
  have hfwd : ∀ z ∈ J, ietMap π ℓn z ∈ Ioo (ietTopLeft π ℓn α') (ietTopRight π ℓn α') := by
    intro z hz
    have hmap := ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self (hJ_sub hz))
    have hdist' : |ietMap π ℓn z - ietCenter π ℓn α'| < 17 * ℓn α / 40 := by
      rw [show ietMap π ℓn z - ietCenter π ℓn α' =
        (z - ietCenter π ℓn α) + (ietMap π ℓn (ietCenter π ℓn α) - ietCenter π ℓn α') by
        rw [hmap, hτ_α]; ring]
      linarith [abs_add_le (z - ietCenter π ℓn α)
        (ietMap π ℓn (ietCenter π ℓn α) - ietCenter π ℓn α'), hJ_dist z hz]
    exact hIoo α' _ (hdist'.trans (by linarith))
  have hbwd_formula : ∀ z ∈ J,
      z - ietTranslationVec π ℓn α' ∈ Ioo (ietTopLeft π ℓn α') (ietTopRight π ℓn α') ∧
      ietMap π.swap ℓn z = z - ietTranslationVec π ℓn α' ∧
      (e ^ (-(rauzyTowerHeightIter π ℓ n α' : ℤ))) z = z - ietTranslationVec π ℓn α' := by
    intro z hz; set y := z - ietTranslationVec π ℓn α'
    have hy_dist : |y - ietCenter π ℓn α'| < 17 * ℓn α / 40 := by
      rw [show y - ietCenter π ℓn α' =
        (z - ietCenter π ℓn α) - (ietMap π ℓn (ietCenter π ℓn α') - ietCenter π ℓn α) by
        dsimp only [y]; rw [hτ_α']; ring]
      linarith [abs_sub (z - ietCenter π ℓn α)
        (ietMap π ℓn (ietCenter π ℓn α') - ietCenter π ℓn α), hJ_dist z hz]
    have hy_mem := hIoo α' y (hy_dist.trans (by linarith))
    have hmap_y : ietMap π ℓn y = z := by
      rw [ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hy_mem)]
      dsimp only [y]; ring
    have hswap : ietMap π.swap ℓn z = y := by rw [← hmap_y, ietMap_swap_ietMap π hℓn.nonneg]
    have hneg_y : (e ^ (-(rauzyTowerHeightIter π ℓ n α' : ℤ))) z = y := by
      have hret_y : (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n α'] y = z := by
        rw [hret α' (Ioo_subset_Ico_self hy_mem), hmap_y]
      rw [← hret_y, zpow_neg_iterate_ietMap]
    exact ⟨hy_mem, hswap, hneg_y⟩
  refine ⟨hJ_sub, hfwd, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hbwd_formula z hz; exact ⟨h2.symm ▸ h1, h3.trans h2.symm⟩
  · by_cases heq_α : α' = α
    · refine ⟨ietTranslationVec π ℓn α, ?_, fun z hz ↦ ?_⟩
      · rw [show ietTranslationVec π ℓn α = ietMap π ℓn (ietCenter π ℓn α) - ietCenter π ℓn α' by
          rw [heq_α, hτ_α]; ring]; linarith
      · have hh : h = rauzyTowerHeightIter π ℓ n α := oddRigidityTime_of_eq π ℓ n heq_α
        have hz_Ioo := hJ_sub hz
        have hstep_Tn : (ietMap π ℓ)^[h] z = ietMap π ℓn z := by
          rw [hh, hret α (Ioo_subset_Ico_self hz_Ioo)]
        have hstep : (ietMap π ℓ)^[h] z = z + ietTranslationVec π ℓn α := by
          rw [hstep_Tn, ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hz_Ioo)]
        obtain ⟨hy_Ioo, hswap_z, hneg_z⟩ := hbwd_formula z hz
        rw [heq_α] at hy_Ioo hswap_z hneg_z
        have hneg_h : (e ^ (-(h : ℤ))) z = z - ietTranslationVec π ℓn α := by rwa [hh]
        have hinv_fwd : ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) = z := by
          rw [hstep_Tn, ietMap_swap_ietMap π hℓn.nonneg]
        exact ⟨hstep, hneg_h, by rw [hstep_Tn, ← heq_α]; exact hfwd z hz,
          hneg_h.symm ▸ hy_Ioo, by rw [hinv_fwd, heq_α]; exact hz_Ioo,
          by rw [hinv_fwd, hswap_z]; ring, fun _ ↦ hstep_Tn, fun hne' ↦ absurd heq_α hne'⟩
    · have hδ_lt : |ietTranslationVec π ℓn α + ietTranslationVec π ℓn α'| < ℓn α / 20 := by
        rw [show ietTranslationVec π ℓn α + ietTranslationVec π ℓn α' =
          (ietMap π ℓn (ietCenter π ℓn α) - ietCenter π ℓn α') +
            (ietMap π ℓn (ietCenter π ℓn α') - ietCenter π ℓn α) by rw [hτ_α, hτ_α']; ring]
        linarith [abs_add_le (ietMap π ℓn (ietCenter π ℓn α) - ietCenter π ℓn α')
          (ietMap π ℓn (ietCenter π ℓn α') - ietCenter π ℓn α)]
      refine ⟨ietTranslationVec π ℓn α + ietTranslationVec π ℓn α', hδ_lt, fun z hz ↦ ?_⟩
      have hh : h = rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n α' :=
        oddRigidityTime_of_ne π ℓ n heq_α
      have hz_Ioo := hJ_sub hz; have hTn_z_Ioo := hfwd z hz
      have hstep_Tn2 : (ietMap π ℓ)^[h] z = ietMap π ℓn (ietMap π ℓn z) := by
        rw [hh, add_comm, Function.iterate_add_apply,
          hret α (Ioo_subset_Ico_self hz_Ioo), hret α' (Ioo_subset_Ico_self hTn_z_Ioo)]
      have hstep : (ietMap π ℓ)^[h] z =
          z + (ietTranslationVec π ℓn α + ietTranslationVec π ℓn α') := by
        rw [hstep_Tn2,
          ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hTn_z_Ioo),
          ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hz_Ioo)]; ring
      have hzd := abs_lt.mp (hJ_dist z hz); have hδd := abs_lt.mp hδ_lt
      have hfwd_Ioo := hIoo α ((ietMap π ℓ)^[h] z)
        (by rw [hstep, abs_lt]; exact ⟨by linarith, by linarith⟩)
      set u := z - (ietTranslationVec π ℓn α + ietTranslationVec π ℓn α')
      have hu_Ioo := hIoo α u (by dsimp only [u]; rw [abs_lt]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨hy_Ioo, hswap_z, _⟩ := hbwd_formula z hz
      have hTn2_u : (ietMap π ℓ)^[h] u = z := by
        have hTn_u : ietMap π ℓn u = z - ietTranslationVec π ℓn α' := by
          rw [ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hu_Ioo)]
          dsimp only [u]; ring
        rw [hh, add_comm, Function.iterate_add_apply, hret α (Ioo_subset_Ico_self hu_Ioo), hTn_u,
          hret α' (Ioo_subset_Ico_self hy_Ioo),
          ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hy_Ioo)]; ring
      have hneg_h : (e ^ (-(h : ℤ))) z = u := by rw [← hTn2_u, zpow_neg_iterate_ietMap]
      have hinv_fwd : ietMap π.swap ℓn ((ietMap π ℓ)^[h] z) = ietMap π ℓn z := by
        rw [hstep_Tn2, ietMap_swap_ietMap π hℓn.nonneg]
      exact ⟨hstep, hneg_h, hfwd_Ioo, hneg_h.symm ▸ hu_Ioo, hinv_fwd.symm ▸ hTn_z_Ioo, by
        rw [hinv_fwd, ietMap_of_mem_ietTopSubinterval hℓn.nonneg (Ioo_subset_Ico_self hz_Ioo),
          hswap_z]; ring, fun h' ↦ absurd h' heq_α, fun _ ↦ hstep_Tn2⟩

end ClaimA3

/-! ### 5. Claim A4 and Midpoint Vanishing -/

section ClaimA4

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

lemma open_floor_subset_Ioo_unit {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (β : 𝒜) {m : ℕ} (hm : m < rauzyTowerHeightIter π ℓ n β) :
    ∃ a : ℝ,
      (ietMap π ℓ)^[m] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
        Ico a (a + rauzyVeechLenIter n π ℓ β) ∧
      (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) β) =
        Ioo a (a + rauzyVeechLenIter n π ℓ β) ∧
      0 ≤ a ∧ a + rauzyVeechLenIter n π ℓ β ≤ 1 := by
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd2 hind.1
    (hind_ne hind n) β hm
  rw [hperm] at hδ; set a := ietTopLeft π (rauzyVeechLenIter n π ℓ) β + δ
  have hsub_eq : ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
      Ico (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) := by ext x; exact mem_ietTopSubinterval_iff
  have hR_eq : ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ = a + rauzyVeechLenIter n π ℓ β := by
    rw [ietTopRight_eq_add]; dsimp only [a]; ring
  have hIco : (ietMap π ℓ)^[m] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
      Ico a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [hsub_eq, image_Ico_of_eq_add (fun x hx ↦ hδ x (hsub_eq.symm ▸ hx)), hR_eq]
  have hIoo : (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) = Ioo a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [image_Ioo_of_eq_add (fun x hx ↦ hδ x (Ioo_subset_Ico_self hx)), hR_eq]
  have hsub_unit : Ico a (a + rauzyVeechLenIter n π ℓ β) ⊆ Ico (0 : ℝ) 1 := by
    rw [← hIco]; rintro _ ⟨x, hx, rfl⟩
    have hmem := ((bijOn_ietMap π hind.1.nonneg).iterate m).mapsTo
      (ietInterval_rauzyVeechLenIter_subset hπ_irred hd2 hind n
        (ietTopSubinterval_subset_ietInterval π hℓn.nonneg β hx))
    rwa [ietInterval_def, hℓ_sum] at hmem
  have hpos := hℓn.pos β
  refine ⟨a, hIco, hIoo, (hsub_unit ⟨le_rfl, by linarith⟩).1, ?_⟩
  by_contra hgt; push Not at hgt
  have hz : max a (1 : ℝ) ∈ Ico a (a + rauzyVeechLenIter n π ℓ β) :=
    ⟨le_max_left _ _, max_lt (by linarith) hgt⟩
  linarith [(hsub_unit hz).2, le_max_right a (1 : ℝ)]

private lemma antisymCocycle_eq_on_open_floor {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {α β : 𝒜} {j m : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hm : m < rauzyTowerHeightIter π ℓ n β)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hne_floor : β ≠ α ∨ m ≠ j) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    (hu₂ : u₂ ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β)) :
    antisymCocycle u₁ = antisymCocycle u₂ := by
  have hπ_irred := hπ.isIrreduciblePermPair hd2
  obtain ⟨a, hIco, hIoo, ha0, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm β hm
  have hnot_half : (1 / 2 : ℝ) ∉ Ico a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [← hIco]
    have hdisj := pairwise_disjoint_rokhlinTowerLevelIter_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n)
      (show (⟨β, ⟨m, hm⟩⟩ : Σ γ : 𝒜, Fin (rauzyTowerHeightIter π ℓ n γ)) ≠ ⟨α, ⟨j, hj⟩⟩ from by
        intro heq; rcases hne_floor with hβα | hmj
        · exact hβα (congrArg Sigma.fst heq)
        · cases heq; exact hmj rfl)
    rw [Function.onFun, Set.disjoint_left] at hdisj; dsimp only at hdisj; rw [hperm] at hdisj
    exact fun hmem ↦ hdisj hmem hhalf_lvl
  rw [hIoo] at hu₁ hu₂; rw [mem_Ico, not_and_or, not_le, not_lt] at hnot_half
  rcases hnot_half with hgt | hle
  · rw [antisymCocycle_of_mem_right ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩,
      antisymCocycle_of_mem_right ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩]
  · rw [antisymCocycle_of_mem_left ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩,
      antisymCocycle_of_mem_left ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩]

private lemma birkhoffSum_split_range {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G)
    (a b : ℕ) (x : X) :
    birkhoffSum T φ (a + b) x =
      (∑ r ∈ Finset.range a, φ (T^[r] x)) + ∑ r ∈ Finset.range b, φ (T^[r] (T^[a] x)) := by
  rw [birkhoffSum_add_right_apply, birkhoffSum, birkhoffSum]

private lemma birkhoffSum_eq_sum_floors_of_eq {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜}
    (heq_α : symmPartner π α = α) {j i : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hi : i < minTowerHeight n π ℓ) {z : ℝ}
    (hz : z ∈ Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
      (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5)) (φ : ℝ → ℤ) :
    let h := oddRigidityTime π ℓ n α
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    ∃ y : ℕ → ℝ,
      birkhoffSum (ietMap π ℓ) φ h x = ∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), φ (y m) ∧
      y j = (ietMap π ℓ)^[i] x ∧
      ∀ m < rauzyTowerHeightIter π ℓ n α,
        y m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α) := by
  intro h x
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2
  set ℓn := rauzyVeechLenIter n π ℓ; set hα := rauzyTowerHeightIter π ℓ n α
  have hh : h = hα := oddRigidityTime_of_eq π ℓ n heq_α
  have hi_lt : i < hα := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α)
  obtain ⟨hJ_sub, hfwd, hbwd, _⟩ := claimA3_rigidity_interval hπ hd3 hind hperm hodd α
  have hz_Ioo := hJ_sub hz
  have hTn_z_Ioo : ietMap π ℓn z ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) := by
    have h1 := hfwd z hz; rwa [heq_α] at h1
  obtain ⟨hTni_z_Ioo, hTni_eq⟩ := hbwd z hz; rw [heq_α] at hTni_z_Ioo hTni_eq
  have hret_α : ∀ w ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α),
      (ietMap π ℓ)^[hα] w = ietMap π ℓn w := fun w hw ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) (β := α) (by rw [hperm]; exact Ioo_subset_Ico_self hw)
    rwa [hperm] at h1
  have hTix : (ietMap π ℓ)^[i] x = (ietMap π ℓ)^[j] z := iterate_ietMap_zpow_neg hind.1.nonneg i _
  by_cases hij : i ≤ j
  · have hx_eq : x = (ietMap π ℓ)^[j - i] z := zpow_neg_iterate_of_le π hind.1.nonneg hij z
    let y : ℕ → ℝ := fun m ↦
      if m < j - i then (ietMap π ℓ)^[m] (ietMap π ℓn z) else (ietMap π ℓ)^[m] z
    refine ⟨y, ?_, by simp [y, show ¬ j < j - i by omega, hTix], fun m _ ↦ by
      dsimp only [y]; split_ifs
      · exact ⟨ietMap π ℓn z, hTn_z_Ioo, rfl⟩
      · exact ⟨z, hz_Ioo, rfl⟩⟩
    conv_lhs => rw [hh, show hα = (hα - (j - i)) + (j - i) by omega]
    rw [birkhoffSum_split_range, hx_eq,
      show (ietMap π ℓ)^[hα - (j - i)] ((ietMap π ℓ)^[j - i] z) = ietMap π ℓn z by
        rw [← Function.iterate_add_apply, show hα - (j - i) + (j - i) = hα by omega,
          hret_α z hz_Ioo]]
    simp only [← Function.iterate_add_apply]
    rw [sum_range_cyclic_shift (N := hα) (k := j - i) (by omega)
      (fun m ↦ φ ((ietMap π ℓ)^[m] (ietMap π ℓn z))) (fun m ↦ φ ((ietMap π ℓ)^[m] z))]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl
  · push Not at hij
    have hxj : x = (ietMap π ℓ)^[hα - (i - j)] (ietMap π.swap ℓn z) := by
      dsimp only [x]; rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt, hTni_eq]
    let y : ℕ → ℝ := fun m ↦
      if m < hα - (i - j) then (ietMap π ℓ)^[m] z else (ietMap π ℓ)^[m] (ietMap π.swap ℓn z)
    refine ⟨y, ?_, by simp [y, show j < hα - (i - j) by omega, hTix], fun m _ ↦ by
      dsimp only [y]; split_ifs
      · exact ⟨z, hz_Ioo, rfl⟩
      · exact ⟨ietMap π.swap ℓn z, hTni_z_Ioo, rfl⟩⟩
    conv_lhs => rw [hh, show hα = (i - j) + (hα - (i - j)) by omega]
    rw [birkhoffSum_split_range, hxj,
      show (ietMap π ℓ)^[i - j] ((ietMap π ℓ)^[hα - (i - j)] (ietMap π.swap ℓn z)) = z by
        rw [← Function.iterate_add_apply, show (i - j) + (hα - (i - j)) = hα by omega,
          hret_α _ hTni_z_Ioo, ietMap_ietMap_swap π (hind.isPosLengthVec hπ_irred hd2 n).nonneg]]
    have hrew := sum_range_cyclic_shift (N := hα) (k := hα - (i - j)) (by omega)
      (fun m ↦ φ ((ietMap π ℓ)^[m] z)) (fun m ↦ φ ((ietMap π ℓ)^[m] (ietMap π.swap ℓn z)))
    rw [show hα - (hα - (i - j)) = i - j by omega] at hrew
    simp only [← Function.iterate_add_apply]
    rw [hrew]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl

private lemma birkhoffSum_eq_sum_floors_of_ne {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜}
    (hne_α : symmPartner π α ≠ α) {j i : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hi : i < minTowerHeight n π ℓ) {z : ℝ}
    (hz : z ∈ Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
      (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5)) (φ : ℝ → ℤ) :
    let h := oddRigidityTime π ℓ n α; let α' := symmPartner π α
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    ∃ (y w : ℕ → ℝ),
      birkhoffSum (ietMap π ℓ) φ h x =
        (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), φ (y m)) +
          ∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α'), φ (w m) ∧
      y j = (ietMap π ℓ)^[i] x ∧
      (∀ m < rauzyTowerHeightIter π ℓ n α,
        y m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) ∧
      (∀ m < rauzyTowerHeightIter π ℓ n α',
        w m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α')
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α')) := by
  intro h α' x
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; set ℓn := rauzyVeechLenIter n π ℓ
  set hα := rauzyTowerHeightIter π ℓ n α; set hα' := rauzyTowerHeightIter π ℓ n α'
  have hh : h = hα + hα' := oddRigidityTime_of_ne π ℓ n hne_α
  have hi_lt' : i < hα' := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α')
  obtain ⟨hJ_sub, hfwd, hbwd, ⟨_, _, hstep_all⟩⟩ :=
    claimA3_rigidity_interval hπ hd3 hind hperm hodd α
  have hz_Ioo := hJ_sub hz; have hTn_z_Ioo := hfwd z hz
  obtain ⟨hTni_z_Ioo, hTni_eq⟩ := hbwd z hz
  obtain ⟨_, _, hfwd_h_Ioo, _, _, _, _, hstep_Tn2⟩ := hstep_all z hz
  have hTn2_z_Ioo : ietMap π ℓn (ietMap π ℓn z) ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) := by
    rw [← hstep_Tn2 hne_α]; exact hfwd_h_Ioo
  have hret : ∀ (β : 𝒜) {u : ℝ}, u ∈ Ioo (ietTopLeft π ℓn β) (ietTopRight π ℓn β) →
      (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] u = ietMap π ℓn u := fun β u hu ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) (β := β) (by rw [hperm]; exact Ioo_subset_Ico_self hu)
    rwa [hperm] at h1
  have hTix : (ietMap π ℓ)^[i] x = (ietMap π ℓ)^[j] z := iterate_ietMap_zpow_neg hind.1.nonneg i _
  by_cases hij : i ≤ j
  · have hx_eq : x = (ietMap π ℓ)^[j - i] z := zpow_neg_iterate_of_le π hind.1.nonneg hij z
    let y : ℕ → ℝ := fun m ↦
      if m < j - i then (ietMap π ℓ)^[m] (ietMap π ℓn (ietMap π ℓn z)) else (ietMap π ℓ)^[m] z
    let w : ℕ → ℝ := fun m ↦ (ietMap π ℓ)^[m] (ietMap π ℓn z)
    refine ⟨y, w, ?_, by simp [y, show ¬ j < j - i by omega, hTix], fun m _ ↦ by
      dsimp only [y]; split_ifs
      · exact ⟨ietMap π ℓn (ietMap π ℓn z), hTn2_z_Ioo, rfl⟩
      · exact ⟨z, hz_Ioo, rfl⟩, fun m _ ↦ ⟨ietMap π ℓn z, hTn_z_Ioo, rfl⟩⟩
    rw [hh, show hα + hα' = ((hα - (j - i)) + hα') + (j - i) by omega,
      birkhoffSum_add_right_apply, birkhoffSum_split_range, birkhoffSum, hx_eq]
    have hmid1 : (ietMap π ℓ)^[hα - (j - i)] ((ietMap π ℓ)^[j - i] z) = ietMap π ℓn z := by
      rw [← Function.iterate_add_apply, show hα - (j - i) + (j - i) = hα by omega, hret α hz_Ioo]
    have hmid2 : (ietMap π ℓ)^[hα - (j - i) + hα'] ((ietMap π ℓ)^[j - i] z) =
        ietMap π ℓn (ietMap π ℓn z) := by
      rw [add_comm (hα - (j - i)) hα', Function.iterate_add_apply, hmid1, hret α' hTn_z_Ioo]
    rw [hmid1, hmid2]
    have hrew := sum_range_cyclic_shift (N := hα) (k := j - i) (by omega)
      (fun m ↦ φ ((ietMap π ℓ)^[m] (ietMap π ℓn (ietMap π ℓn z))))
      (fun m ↦ φ ((ietMap π ℓ)^[m] z))
    have hy_eq : (∑ m ∈ Finset.range hα,
        if m < j - i then φ ((ietMap π ℓ)^[m] (ietMap π ℓn (ietMap π ℓn z)))
        else φ ((ietMap π ℓ)^[m] z)) = ∑ m ∈ Finset.range hα, φ (y m) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl
    simp only [← Function.iterate_add_apply]; rw [← hy_eq, ← hrew]; dsimp only [w]; ring
  · push Not at hij
    have hxj : x = (ietMap π ℓ)^[hα' - (i - j)] (ietMap π.swap ℓn z) := by
      dsimp only [x]; rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt', hTni_eq]
    let y : ℕ → ℝ := fun m ↦ (ietMap π ℓ)^[m] z
    let w : ℕ → ℝ := fun m ↦
      if m < hα' - (i - j) then (ietMap π ℓ)^[m] (ietMap π ℓn z)
      else (ietMap π ℓ)^[m] (ietMap π.swap ℓn z)
    refine ⟨y, w, ?_, hTix.symm, fun m _ ↦ ⟨z, hz_Ioo, rfl⟩, fun m _ ↦ by
      dsimp only [w]; split_ifs
      · exact ⟨ietMap π ℓn z, hTn_z_Ioo, rfl⟩
      · exact ⟨ietMap π.swap ℓn z, hTni_z_Ioo, rfl⟩⟩
    rw [hh, show hα + hα' = ((i - j) + hα) + (hα' - (i - j)) by omega,
      birkhoffSum_add_right_apply, birkhoffSum_split_range, birkhoffSum, hxj]
    have hmid1 : (ietMap π ℓ)^[i - j] ((ietMap π ℓ)^[hα' - (i - j)] (ietMap π.swap ℓn z)) = z := by
      rw [← Function.iterate_add_apply, show (i - j) + (hα' - (i - j)) = hα' by omega,
        hret α' hTni_z_Ioo, ietMap_ietMap_swap π (hind.isPosLengthVec hπ_irred hd2 n).nonneg]
    have hmid2 : (ietMap π ℓ)^[i - j + hα] ((ietMap π ℓ)^[hα' - (i - j)] (ietMap π.swap ℓn z)) =
        ietMap π ℓn z := by
      rw [add_comm (i - j) hα, Function.iterate_add_apply, hmid1, hret α hz_Ioo]
    rw [hmid1, hmid2]
    have hrew := sum_range_cyclic_shift (N := hα') (k := hα' - (i - j)) (by omega)
      (fun m ↦ φ ((ietMap π ℓ)^[m] (ietMap π ℓn z)))
      (fun m ↦ φ ((ietMap π ℓ)^[m] (ietMap π.swap ℓn z)))
    rw [show hα' - (hα' - (i - j)) = i - j by omega] at hrew
    have hw_eq : (∑ m ∈ Finset.range hα',
        if m < hα' - (i - j) then φ ((ietMap π ℓ)^[m] (ietMap π ℓn z))
        else φ ((ietMap π ℓ)^[m] (ietMap π.swap ℓn z))) = ∑ m ∈ Finset.range hα', φ (w m) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [w]; split_ifs <;> rfl
    simp only [← Function.iterate_add_apply]; rw [← hw_eq, ← hrew]; dsimp only [y]; ring

/-- **Claim A4** (repaired for `symmPartner π α = α`): for any `0 ≤ i < minTowerHeight n π ℓ` and
`x ∈ T^{-i} (T^j (c^n_α - 2 λ^n_α / 5, c^n_α + 2 λ^n_α / 5))`,
`S_h f(x) - S_h f(1/2) = f(T^i x)`. -/
theorem claimA4_birkhoffSum_sub_half {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2})
    {i : ℕ} (hi : i < minTowerHeight n π ℓ) {x : ℝ}
    (hx : x ∈ (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ''
      ((ietMap π ℓ)^[j] '' Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
        (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5))) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (oddRigidityTime π ℓ n α) x -
      birkhoffSum (ietMap π ℓ) antisymCocycle (oddRigidityTime π ℓ n α) (1 / 2) =
        antisymCocycle ((ietMap π ℓ)^[i] x) := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx; set p := rauzyProj π ℓ n (1 / 2)
  have hp_close :=
    claimA2_proj_close_to_center hπ hd_odd hd3 hind hperm hodd hj hhalf_lvl hhalf_proj
  have hp_J : p ∈ Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
      (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5) := by
    rw [abs_lt] at hp_close; have := hℓn.pos α; dsimp only [p]; exact ⟨by linarith, by linarith⟩
  have hp_it : (ietMap π ℓ)^[j] p = 1 / 2 :=
    (rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) hj (by rwa [hperm])).2.2
  have h0_lt : 0 < minTowerHeight n π ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (le_minTowerHeight_iff.mpr fun β ↦ rauzyTowerHeightIter_pos hπ_irred hd2 hind n β)
  have hhalf_eq :
      (ietRealPerm π hind.1.nonneg ^ (-((0 : ℕ) : ℤ))) ((ietMap π ℓ)^[j] p) = 1 / 2 := by
    simp [hp_it]
  have hcancel_y : ∀ (y y' : ℕ → ℝ),
      y j = (ietMap π ℓ)^[i] ((ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) →
      y' j = (ietMap π ℓ)^[0] (1 / 2) →
      (∀ m < rauzyTowerHeightIter π ℓ n α,
        y m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) →
      (∀ m < rauzyTowerHeightIter π ℓ n α,
        y' m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) →
      (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), antisymCocycle (y m)) -
        (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), antisymCocycle (y' m)) =
        antisymCocycle ((ietMap π ℓ)^[i]
          ((ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z))) := by
    intro y y' hyj hy'j hym hy'm
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun m hm hmj ↦ by
        have hm_lt := Finset.mem_range.mp hm
        rw [antisymCocycle_eq_on_open_floor hπ hd2 hℓ_sum hind hperm hj hm_lt hhalf_lvl (Or.inr hmj)
          (hym m hm_lt) (hy'm m hm_lt), sub_self])
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h),
      hyj, hy'j, Function.iterate_zero_apply, antisymCocycle_half, sub_zero]
  by_cases heq_α : symmPartner π α = α
  · obtain ⟨y, hy_sum, hy_j, hy_mem⟩ :=
      birkhoffSum_eq_sum_floors_of_eq hπ hd3 hind hperm hodd heq_α hj hi hz antisymCocycle
    obtain ⟨y', hy'_sum, hy'_j, hy'_mem⟩ :=
      birkhoffSum_eq_sum_floors_of_eq hπ hd3 hind hperm hodd heq_α hj h0_lt hp_J antisymCocycle
    rw [hhalf_eq] at hy'_sum hy'_j; rw [hy_sum, hy'_sum]
    exact hcancel_y y y' hy_j hy'_j hy_mem hy'_mem
  · obtain ⟨y, w, hyw_sum, hy_j, hy_mem, hw_mem⟩ :=
      birkhoffSum_eq_sum_floors_of_ne hπ hd3 hind hperm hodd heq_α hj hi hz antisymCocycle
    obtain ⟨y', w', hyw'_sum, hy'_j, hy'_mem, hw'_mem⟩ :=
      birkhoffSum_eq_sum_floors_of_ne hπ hd3 hind hperm hodd heq_α hj h0_lt hp_J antisymCocycle
    rw [hhalf_eq] at hyw'_sum hy'_j
    have hdiff_w :
        (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n (symmPartner π α)), antisymCocycle (w m)) -
        (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n (symmPartner π α)),
          antisymCocycle (w' m)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have hm_lt := Finset.mem_range.mp hm
        rw [antisymCocycle_eq_on_open_floor hπ hd2 hℓ_sum hind hperm hj hm_lt hhalf_lvl
          (Or.inl heq_α) (hw_mem m hm_lt) (hw'_mem m hm_lt), sub_self]
    have hdiff_y := hcancel_y y y' hy_j hy'_j hy_mem hy'_mem
    rw [hyw_sum, hyw'_sum]; linarith

/-- Vanishing of the Birkhoff sum at `1/2` for the repaired rigidity time
`h = oddRigidityTime π ℓ n α`. -/
theorem birkhoffSum_antisymCocycle_oddRigidityTime_half_eq_zero {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_odd : Odd (Fintype.card 𝒜)) (hd3 : 3 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hodd : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetOdd 𝒜) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (oddRigidityTime π ℓ n α) (1 / 2) = 0 := by
  have hd2 : 2 ≤ Fintype.card 𝒜 := by omega
  have hπ_irred := hπ.isIrreduciblePermPair hd2; have hℓn := hind.isPosLengthVec hπ_irred hd2 n
  set e := ietRealPerm π hind.1.nonneg; set h := oddRigidityTime π ℓ n α
  set p := rauzyProj π ℓ n (1 / 2)
  set J := Ioo (rvCenter n π ℓ α - 2 * rauzyVeechLenIter n π ℓ α / 5)
    (rvCenter n π ℓ α + 2 * rauzyVeechLenIter n π ℓ α / 5)
  have hp_close :=
    claimA2_proj_close_to_center hπ hd_odd hd3 hind hperm hodd hj hhalf_lvl hhalf_proj
  have hpos_α := hℓn.pos α
  have hp_J : p ∈ J := by rw [abs_lt] at hp_close; exact ⟨by linarith, by linarith⟩
  obtain ⟨_, _, _, ⟨δh, hδh_lt, hstep_all⟩⟩ := claimA3_rigidity_interval hπ hd3 hind hperm hodd α
  obtain ⟨_, hp_bwd, hp_fwd_Ioo, _, _, _, _, _⟩ := hstep_all p hp_J
  have hp_neg_J : (e ^ (-(h : ℤ))) p ∈ J := by
    rw [hp_bwd, mem_Ioo]; rw [abs_lt] at hp_close hδh_lt; exact ⟨by linarith, by linarith⟩
  have hp_it : (ietMap π ℓ)^[j] p = 1 / 2 :=
    (rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd2 hind.1
      (hind_ne hind n) hj (by rwa [hperm])).2.2
  have hneg_half_eq : (e ^ (-(h : ℤ))) (1 / 2) = (ietMap π ℓ)^[j] ((e ^ (-(h : ℤ))) p) := by
    rw [← hp_it, ← ietRealPerm_zpow_natCast π hind.1.nonneg,
      ← ietRealPerm_zpow_natCast π hind.1.nonneg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_add, add_comm]
  have h0_lt : 0 < minTowerHeight n π ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (le_minTowerHeight_iff.mpr fun β ↦ rauzyTowerHeightIter_pos hπ_irred hd2 hind n β)
  have hA4 : birkhoffSum (ietMap π ℓ) antisymCocycle h ((e ^ (-(h : ℤ))) (1 / 2)) -
      birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) =
        antisymCocycle ((e ^ (-(h : ℤ))) (1 / 2)) := by
    have hmem : (e ^ (-(h : ℤ))) (1 / 2) ∈
        (ietRealPerm π hind.1.nonneg ^ (-((0 : ℕ) : ℤ))) '' ((ietMap π ℓ)^[j] '' J) :=
      ⟨(ietMap π ℓ)^[j] ((e ^ (-(h : ℤ))) p), ⟨(e ^ (-(h : ℤ))) p, hp_neg_J, rfl⟩, by
        rw [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq, hneg_half_eq]⟩
    simpa only [Function.iterate_zero_apply] using
      claimA4_birkhoffSum_sub_half hπ hd_odd hd3 hℓ_sum hind hperm hodd hj hhalf_lvl
        hhalf_proj h0_lt hmem
  have havoid_nat : ∀ k < h, (ietMap π ℓ)^[k] (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := fun k _ ↦ by
    have hk := havoid (k : ℤ); rwa [ietRealPerm_zpow_natCast] at hk
  have hcancel :=
    hπ.birkhoffSum_antisymCocycle_two_mul_zpow_neg_half hind.1.nonneg hℓ_sum havoid_nat
  have h2h : birkhoffSum (ietMap π ℓ) antisymCocycle (2 * h) ((e ^ (-(h : ℤ))) (1 / 2)) =
      birkhoffSum (ietMap π ℓ) antisymCocycle h ((e ^ (-(h : ℤ))) (1 / 2)) +
        birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) := by
    rw [two_mul, birkhoffSum_add_right_apply, iterate_ietMap_zpow_neg]
  have hconj : (e ^ (-(h : ℤ))) (1 / 2) = unitInvolution ((ietMap π ℓ)^[h] (1 / 2)) := by
    have horb : ∀ k < h, (e ^ (k : ℤ)) (1 / 2) ∈
        ⋃ β : 𝒜, Ioo (ietTopLeft π ℓ β) (ietTopRight π ℓ β) := fun k hk ↦ by
      rw [ietRealPerm_zpow_natCast, mem_iUnion_Ioo_ietTop_iff π hind.1.nonneg]
      exact ⟨((bijOn_ietMap π hind.1.nonneg).iterate k).mapsTo
        (by rw [ietInterval_def, hℓ_sum]; norm_num), havoid_nat k hk⟩
    have hc := hπ.ietRealPerm_zpow_neg_intervalInvolution hind.1.nonneg horb
    rwa [hℓ_sum, ← unitInvolution_def, unitInvolution_half, ietRealPerm_zpow_natCast] at hc
  have hfwd_half_Ioo : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨a, _, hIoo, ha0, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm α hj
    have hmem : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo a (a + rauzyVeechLenIter n π ℓ α) := by
      rw [← hIoo, show (ietMap π ℓ)^[h] (1 / 2) = (ietMap π ℓ)^[j] ((ietMap π ℓ)^[h] p) by
        rw [← hp_it, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]]
      exact ⟨(ietMap π ℓ)^[h] p, hp_fwd_Ioo, rfl⟩
    exact ⟨lt_of_le_of_lt ha0 hmem.1, lt_of_lt_of_le hmem.2 ha1⟩
  have hodd_f : antisymCocycle ((ietMap π ℓ)^[h] (1 / 2)) =
      -antisymCocycle ((e ^ (-(h : ℤ))) (1 / 2)) := by
    rw [hconj, unitInvolution_apply]
    exact isOddCocycle_iff.mp isOddCocycle_antisymCocycle _ hfwd_half_Ioo
  dsimp only [e] at hA4 h2h hodd_f; omega

end ClaimA4

end Papers.arxiv_2304_01868

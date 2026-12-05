module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.KServerDefs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Offline $k$-Server on $231$-Avoiding Inputs and Symmetries

Formalization of Section 6.1.1 of Berendsohn, Kozma, and Opler (`arXiv:2310.04236v1`), under
standard Lean axioms.

## Main declarations

- `IsWeightedBoundedPartition` and `phiWeightedBound`: weighted `p`-bounded partitions of `n`
  and the supremum functional `φ(n, p)` satisfying superadditivity under convex combinations
  (`phiWeightedBound_convex_comb`, Observation `p:k-server-231-ub:phi_obs`) and Jensen's
  concavity bound (`phiWeightedBound_le_rpow`).
- `exists_kServerScheduleOn_avoids231`, `exists_kServerScheduleOn_avoids231_of_thresh`, and
  `kServerOpt_le_of_avoids231` (**Theorem `p:k-server-231-ub`**):
  `OPT_k(X) ≤ 4 k n^{1/k} + k(k - 1) + 1` for `231`-avoiding inputs.
- `kServerOpt_le_of_avoids213`, `kServerOpt_le_of_avoids132`, and `kServerOpt_le_of_avoids312`:
  symmetric upper bounds for `213`-, `132`-, and `312`-avoiding inputs via value complementation
  and sequence reversal.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Weighted $p$-Bounded Partitions and $\phi(n, p)$ (Section 6.1.1) -/

/-- A weighted `p`-bounded partition of `n`: a nonempty family of nonnegative weights
`w : Fin u → ℝ` summing to `1` and parts `part : Fin u → ℕ` bounded by `p` summing to `n`. -/
def IsWeightedBoundedPartition (n p u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ) : Prop :=
  1 ≤ u ∧ (∀ i : Fin u, 0 ≤ w i) ∧ (∑ i : Fin u, w i = 1) ∧
  (∀ i : Fin u, part i ≤ p) ∧ (∑ i : Fin u, part i = n)

theorem isWeightedBoundedPartition_def (n p u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ) :
    IsWeightedBoundedPartition n p u w part ↔
      1 ≤ u ∧ (∀ i : Fin u, 0 ≤ w i) ∧ (∑ i : Fin u, w i = 1) ∧
      (∀ i : Fin u, part i ≤ p) ∧ (∑ i : Fin u, part i = n) := Iff.rfl

/-- Maximum weighted sum `φ_g(n, p) = sup ∑ w_i g(part_i)` over all weighted `p`-bounded
partitions of `n`. -/
noncomputable def phiWeightedBound (g : ℕ → ℝ) (n p : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ (u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ),
    IsWeightedBoundedPartition n p u w part ∧ ∑ i : Fin u, w i * g (part i) = v }

theorem phiWeightedBound_def (g : ℕ → ℝ) (n p : ℕ) :
    phiWeightedBound g n p =
      sSup { v : ℝ | ∃ (u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ),
        IsWeightedBoundedPartition n p u w part ∧ ∑ i : Fin u, w i * g (part i) = v } := rfl

private theorem phiWeightedBound_bddAbove (g : ℕ → ℝ) (n p : ℕ) :
    BddAbove { v : ℝ | ∃ (u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ),
      IsWeightedBoundedPartition n p u w part ∧ ∑ i : Fin u, w i * g (part i) = v } := by
  let M : ℝ := (Finset.Iic p).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le p)⟩ g
  refine ⟨M, ?_⟩; rintro _ ⟨u, w, part, ⟨_, hw0, hw1, hpart_p, _⟩, rfl⟩
  calc ∑ i : Fin u, w i * g (part i)
    _ ≤ ∑ i : Fin u, w i * M := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_Iic.mpr (hpart_p i))) (hw0 i)
    _ = (∑ i : Fin u, w i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw1, one_mul]

private theorem exists_weightedBoundedPartition (n p : ℕ) (h : n = 0 ∨ 1 ≤ p) :
    ∃ (u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ), IsWeightedBoundedPartition n p u w part := by
  rcases h with rfl | hp1
  · exact ⟨1, fun _ ↦ 1, fun _ ↦ 0, le_rfl, fun _ ↦ zero_le_one, by simp,
      fun _ ↦ Nat.zero_le p, by simp⟩
  · refine ⟨n + 1, fun _ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ),
      fun i ↦ if i.val < n then 1 else 0, Nat.le_add_left 1 n, fun _ ↦ by positivity, ?_,
      fun i ↦ by dsimp only; split_ifs; exacts [hp1, Nat.zero_le p], ?_⟩
    · have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hpos
    · rw [Fin.sum_univ_castSucc]
      have hpref : (∑ i : Fin n, if (i.castSucc).val < n then 1 else 0) = n := by
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      simp only [hpref, Fin.val_last, lt_irrefl, ↓reduceIte, add_zero]

private theorem phiWeightedBound_nonempty (g : ℕ → ℝ) (n p : ℕ) (h : n = 0 ∨ 1 ≤ p) :
    { v : ℝ | ∃ (u : ℕ) (w : Fin u → ℝ) (part : Fin u → ℕ),
      IsWeightedBoundedPartition n p u w part ∧ ∑ i : Fin u, w i * g (part i) = v }.Nonempty := by
  rcases exists_weightedBoundedPartition n p h with ⟨u, w, part, hp⟩
  exact ⟨∑ i : Fin u, w i * g (part i), u, w, part, hp, rfl⟩

theorem le_phiWeightedBound {g : ℕ → ℝ} {n p u : ℕ} {w : Fin u → ℝ} {part : Fin u → ℕ}
    (hp : IsWeightedBoundedPartition n p u w part) :
    ∑ i : Fin u, w i * g (part i) ≤ phiWeightedBound g n p :=
  le_csSup (phiWeightedBound_bddAbove g n p) ⟨u, w, part, hp, rfl⟩

theorem le_phiWeightedBound_self (g : ℕ → ℝ) {n p : ℕ} (hnp : n ≤ p) :
    g n ≤ phiWeightedBound g n p := by
  simpa using le_phiWeightedBound (g := g) (n := n) (p := p) (u := 1)
    (w := fun _ ↦ 1) (part := fun _ ↦ n)
    ⟨le_rfl, fun _ ↦ zero_le_one, by simp, fun _ ↦ hnp, by simp⟩

private theorem combineWeightedBoundedPartitions {g : ℕ → ℝ} {n₁ n₂ n p u₁ u₂ : ℕ}
    {w₁ : Fin u₁ → ℝ} {part₁ : Fin u₁ → ℕ} {w₂ : Fin u₂ → ℝ} {part₂ : Fin u₂ → ℕ}
    (hp₁ : IsWeightedBoundedPartition n₁ p u₁ w₁ part₁)
    (hp₂ : IsWeightedBoundedPartition n₂ p u₂ w₂ part₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ = 1) (hn : n₁ + n₂ = n) :
    α₁ * (∑ i : Fin u₁, w₁ i * g (part₁ i)) + α₂ * (∑ j : Fin u₂, w₂ j * g (part₂ j)) ≤
      phiWeightedBound g n p := by
  let w : Fin (u₁ + u₂) → ℝ := Fin.append (fun i ↦ α₁ * w₁ i) (fun j ↦ α₂ * w₂ j)
  let part : Fin (u₁ + u₂) → ℕ := Fin.append part₁ part₂
  have hp : IsWeightedBoundedPartition n p (u₁ + u₂) w part := by
    refine ⟨by have := hp₁.1; omega, fun k ↦ Fin.addCases
        (fun i ↦ by simp only [w, Fin.append_left]; exact mul_nonneg hα₁ (hp₁.2.1 i))
        (fun j ↦ by simp only [w, Fin.append_right]; exact mul_nonneg hα₂ (hp₂.2.1 j)) k, ?_,
      fun k ↦ Fin.addCases
        (fun i ↦ by simp only [part, Fin.append_left]; exact hp₁.2.2.2.1 i)
        (fun j ↦ by simp only [part, Fin.append_right]; exact hp₂.2.2.2.1 j) k, ?_⟩
    · dsimp only [w]; rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum, hp₁.2.2.1, hp₂.2.2.1]
      linarith
    · dsimp only [part]; rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hp₁.2.2.2.2, hp₂.2.2.2.2, hn]
  have hval : ∑ k : Fin (u₁ + u₂), w k * g (part k) =
      α₁ * (∑ i : Fin u₁, w₁ i * g (part₁ i)) + α₂ * (∑ j : Fin u₂, w₂ j * g (part₂ j)) := by
    dsimp only [w, part]; rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
  rw [← hval]; exact le_phiWeightedBound hp

/-- **Observation `p:k-server-231-ub:phi_obs`**: `φ_g(n, p)` is superadditive under convex
combinations of partition sizes. -/
theorem phiWeightedBound_convex_comb (g : ℕ → ℝ) {n₁ n₂ n p : ℕ}
    (hn₁ : n₁ = 0 ∨ 1 ≤ p) (hn₂ : n₂ = 0 ∨ 1 ≤ p)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ = 1) (hn : n₁ + n₂ = n) :
    α₁ * phiWeightedBound g n₁ p + α₂ * phiWeightedBound g n₂ p ≤ phiWeightedBound g n p := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · have hα₂_eq : α₂ = 1 := by linarith
    subst hα₂_eq; simp only [zero_mul, zero_add, one_mul]
    refine csSup_le (phiWeightedBound_nonempty g n₂ p hn₂) ?_
    rintro _ ⟨u₂, w₂, part₂, hp₂, rfl⟩
    rcases exists_weightedBoundedPartition n₁ p hn₁ with ⟨u₁, w₁, part₁, hp₁⟩
    simpa using combineWeightedBoundedPartitions (g := g) hp₁ hp₂ le_rfl zero_le_one
      (zero_add 1) hn
  · rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
    · have hα₁_eq : α₁ = 1 := by linarith
      subst hα₁_eq; simp only [zero_mul, add_zero, one_mul]
      refine csSup_le (phiWeightedBound_nonempty g n₁ p hn₁) ?_
      rintro _ ⟨u₁, w₁, part₁, hp₁, rfl⟩
      rcases exists_weightedBoundedPartition n₂ p hn₂ with ⟨u₂, w₂, part₂, hp₂⟩
      simpa using combineWeightedBoundedPartitions (g := g) hp₁ hp₂ zero_le_one le_rfl
        (add_zero 1) hn
    · have hstep1 : ∀ (u₂ : ℕ) (w₂ : Fin u₂ → ℝ) (part₂ : Fin u₂ → ℕ),
          IsWeightedBoundedPartition n₂ p u₂ w₂ part₂ →
          α₁ * phiWeightedBound g n₁ p + α₂ * (∑ j : Fin u₂, w₂ j * g (part₂ j)) ≤
            phiWeightedBound g n p := by
        intro u₂ w₂ part₂ hp₂
        have hsup1 : phiWeightedBound g n₁ p ≤
            (phiWeightedBound g n p - α₂ * (∑ j : Fin u₂, w₂ j * g (part₂ j))) / α₁ := by
          refine csSup_le (phiWeightedBound_nonempty g n₁ p hn₁) ?_
          rintro _ ⟨u₁, w₁, part₁, hp₁, rfl⟩
          rw [le_div_iff₀ hα₁_pos]
          have := combineWeightedBoundedPartitions (g := g) hp₁ hp₂ hα₁ hα₂ hα hn; linarith
        have := (le_div_iff₀ hα₁_pos).mp hsup1; linarith
      have hsup2 : phiWeightedBound g n₂ p ≤
          (phiWeightedBound g n p - α₁ * phiWeightedBound g n₁ p) / α₂ := by
        refine csSup_le (phiWeightedBound_nonempty g n₂ p hn₂) ?_
        rintro _ ⟨u₂, w₂, part₂, hp₂, rfl⟩
        rw [le_div_iff₀ hα₂_pos]; have := hstep1 u₂ w₂ part₂ hp₂; linarith
      have := (le_div_iff₀ hα₂_pos).mp hsup2; linarith

theorem phiWeightedBound_mono_n (g : ℕ → ℝ) {n₁ n₂ p : ℕ} (hn : n₁ ≤ n₂) (hp : 1 ≤ p) :
    phiWeightedBound g n₁ p ≤ phiWeightedBound g n₂ p := by
  refine csSup_le (phiWeightedBound_nonempty g n₁ p (Or.inr hp)) ?_
  rintro _ ⟨u, w, part, hp₁, rfl⟩
  let d := n₂ - n₁
  let w' : Fin (u + d) → ℝ := Fin.append w (fun _ ↦ 0)
  let part' : Fin (u + d) → ℕ := Fin.append part (fun _ ↦ 1)
  have hp' : IsWeightedBoundedPartition n₂ p (u + d) w' part' := by
    refine ⟨by have := hp₁.1; omega,
      fun k ↦ Fin.addCases (fun i ↦ by simp only [w', Fin.append_left]; exact hp₁.2.1 i)
        (fun _ ↦ by simp [w']) k, ?_,
      fun k ↦ Fin.addCases (fun i ↦ by simp only [part', Fin.append_left]; exact hp₁.2.2.2.1 i)
        (fun _ ↦ by simp [part', hp]) k, ?_⟩
    · dsimp only [w']; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hp₁.2.2.1]
    · dsimp only [part']; rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hp₁.2.2.2.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; dsimp only [d]; omega
  have hval : ∑ k : Fin (u + d), w' k * g (part' k) = ∑ i : Fin u, w i * g (part i) := by
    dsimp only [w', part']; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  rw [← hval]; exact le_phiWeightedBound hp'

private theorem phiWeightedBound_subconvex_sum_eq (g : ℕ → ℝ) :
    ∀ {u n p : ℕ} (w : Fin u → ℝ) (part : Fin u → ℕ) {α : ℝ},
      0 ≤ α → (∀ i, 0 ≤ w i) → (∑ i : Fin u, w i = α) → (∑ i : Fin u, part i ≤ n) →
      1 ≤ p → ∑ i : Fin u, w i * phiWeightedBound g (part i) p ≤ α * phiWeightedBound g n p
  | 0, _, _, _, _, α, _, _, hα_sum, _, _ => by
    simp only [Fin.sum_univ_zero] at hα_sum ⊢; rw [← hα_sum, zero_mul]
  | u + 1, n, p, w, part, α, hα, hw0, hα_sum, hpart_sum, hp => by
    rw [Fin.sum_univ_succ] at hα_sum hpart_sum ⊢
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hw_zero : ∀ i : Fin (u + 1), w i = 0 := fun i ↦ le_antisymm
        (le_trans (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i))
          (by rw [Fin.sum_univ_succ]; exact hα_sum.le)) (hw0 i)
      simp [hw_zero]
    · let α₀ := w 0; let α' := ∑ i : Fin u, w i.succ
      have hih := phiWeightedBound_subconvex_sum_eq g (fun i : Fin u ↦ w i.succ)
        (fun i : Fin u ↦ part i.succ) (Finset.sum_nonneg fun i _ ↦ hw0 i.succ)
        (fun i ↦ hw0 i.succ) rfl (show ∑ i : Fin u, part i.succ ≤ n - part 0 by omega) hp
      have hconv := phiWeightedBound_convex_comb g (n₁ := part 0) (n₂ := n - part 0) (n := n)
        (Or.inr hp) (Or.inr hp) (α₁ := α₀ / α) (α₂ := α' / α)
        (div_nonneg (hw0 0) (le_of_lt hα_pos))
        (div_nonneg (Finset.sum_nonneg fun i _ ↦ hw0 i.succ) (le_of_lt hα_pos))
        (by rw [← add_div, show α₀ + α' = α from hα_sum, div_self (ne_of_gt hα_pos)]) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hα_pos)
      have hsimp : α * ((α₀ / α) * phiWeightedBound g (part 0) p +
            (α' / α) * phiWeightedBound g (n - part 0) p) =
          α₀ * phiWeightedBound g (part 0) p + α' * phiWeightedBound g (n - part 0) p := by
        have hne : α ≠ 0 := ne_of_gt hα_pos
        calc α * ((α₀ / α) * phiWeightedBound g (part 0) p +
              (α' / α) * phiWeightedBound g (n - part 0) p)
          _ = (α * (α₀ / α)) * phiWeightedBound g (part 0) p +
              (α * (α' / α)) * phiWeightedBound g (n - part 0) p := by ring
          _ = α₀ * phiWeightedBound g (part 0) p + α' * phiWeightedBound g (n - part 0) p := by
              rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
      rw [hsimp] at hmul; linarith

theorem phiWeightedBound_subconvex_sum (g : ℕ → ℝ) {u n p : ℕ}
    (w : Fin u → ℝ) (part : Fin u → ℕ)
    (hw0 : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin u, w i ≤ 1)
    (hpart_sum : ∑ i : Fin u, part i ≤ n) (hp : 1 ≤ p) (hg0 : 0 ≤ g 0) :
    ∑ i : Fin u, w i * phiWeightedBound g (part i) p ≤ phiWeightedBound g n p := by
  have h1 := phiWeightedBound_subconvex_sum_eq g w part
    (Finset.sum_nonneg fun i _ ↦ hw0 i) hw0 rfl hpart_sum hp
  have hphi0 : 0 ≤ phiWeightedBound g n p :=
    le_trans hg0 (le_trans (le_phiWeightedBound_self g (Nat.zero_le p))
      (phiWeightedBound_mono_n g (Nat.zero_le n) hp))
  exact le_trans h1 (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hw0 i])

/-- Jensen concavity upper bound for `φ_g(n, p)` when `g(m) ≤ A * m ^ q + B` with `0 ≤ q ≤ 1`. -/
theorem phiWeightedBound_le_rpow {g : ℕ → ℝ} {n p : ℕ} (hnp : n = 0 ∨ 1 ≤ p)
    {q A B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A)
    (hg : ∀ m ≤ p, g m ≤ A * (m : ℝ) ^ q + B) :
    phiWeightedBound g n p ≤ A * (p : ℝ) ^ q + B := by
  refine csSup_le (phiWeightedBound_nonempty g n p hnp) ?_
  rintro _ ⟨u, w, part, ⟨_, hw0, hw1, hpart_p, _⟩, rfl⟩
  have hjensen := (Real.concaveOn_rpow hq0 hq1).le_map_sum (t := Finset.univ) (w := w)
    (p := fun i : Fin u ↦ (part i : ℝ)) (fun i _ ↦ hw0 i) hw1 (fun _ _ ↦ Nat.cast_nonneg _)
  simp only [smul_eq_mul] at hjensen
  have hsum_part_le : ∑ i : Fin u, w i * (part i : ℝ) ≤ (p : ℝ) := by
    calc ∑ i : Fin u, w i * (part i : ℝ)
      _ ≤ ∑ i : Fin u, w i * (p : ℝ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast hpart_p i) (hw0 i)
      _ = (∑ i : Fin u, w i) * (p : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (p : ℝ) := by rw [hw1, one_mul]
  have hrpow_le : (∑ i : Fin u, w i * (part i : ℝ)) ^ q ≤ (p : ℝ) ^ q :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (Nat.cast_nonneg _))
      hsum_part_le hq0
  calc ∑ i : Fin u, w i * g (part i)
    _ ≤ ∑ i : Fin u, w i * (A * (part i : ℝ) ^ q + B) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hg (part i) (hpart_p i)) (hw0 i)
    _ = A * (∑ i : Fin u, w i * (part i : ℝ) ^ q) + (∑ i : Fin u, w i) * B := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ A,
          Finset.mul_sum, Finset.sum_mul]
    _ = A * (∑ i : Fin u, w i * (part i : ℝ) ^ q) + B := by rw [hw1, one_mul]
    _ ≤ A * (p : ℝ) ^ q + B := by
        linarith [mul_le_mul_of_nonneg_left (le_trans hjensen hrpow_le) hA]

theorem floor_rpow_ratio_bounds (d r : ℕ) :
    let N : ℝ := ((r + 1 : ℕ) : ℝ)
    let p : ℕ := ⌊N ^ (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))⌋₊
    1 ≤ p ∧
    (p : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) ∧
    N / (p : ℝ) ≤ 2 * N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
  intro N p
  have hN_ge1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast Nat.le_add_left 1 r
  have hN_pos : (0 : ℝ) < N := by linarith
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd2_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  set qexp : ℝ := ((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)
  have h1_le_pow : (1 : ℝ) ≤ N ^ qexp := Real.one_le_rpow hN_ge1 (by positivity)
  have hp1 : 1 ≤ p := Nat.le_floor (by exact_mod_cast h1_le_pow)
  have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_le : (p : ℝ) ≤ N ^ qexp := Nat.floor_le (by positivity)
  have hlt_p1 : N ^ qexp < (p : ℝ) + 1 := Nat.lt_floor_add_one (N ^ qexp)
  have hpow_le_2p : N ^ qexp ≤ 2 * (p : ℝ) := by linarith [hp1_real, hlt_p1]
  refine ⟨hp1, ?_, ?_⟩
  · calc (p : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
      _ ≤ (N ^ qexp) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (le_of_lt hp_pos) hp_le (by positivity)
      _ = N ^ (qexp * ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := (Real.rpow_mul (le_of_lt hN_pos) _ _).symm
      _ = N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
          congr 1; dsimp only [qexp]; field_simp [ne_of_gt hd1_pos]
  · rw [div_le_iff₀ hp_pos]
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ = N ^ (qexp + (1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
          congr 1; dsimp only [qexp]; push_cast; field_simp [ne_of_gt hd2_pos]; ring
      _ = N ^ qexp * N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := Real.rpow_add hN_pos _ _
      _ ≤ (2 * (p : ℝ)) * N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le_2p (Real.rpow_nonneg (le_of_lt hN_pos) _)
      _ = 2 * N ^ ((1 : ℝ) / ((d + 2 : ℕ) : ℝ)) * (p : ℝ) := by ring

/-! ### 2. $231$-Avoiding Inputs and Symmetries (Section 6.1.1, Theorem `p:k-server-231-ub`) -/

/-- Initial server configuration on `[a, c]` in Section 6.1.1: server `0` at `c`,
remaining `k - 1` servers at `a`. -/
def init231 (k : ℕ) (a c : ℝ) : Fin k → ℝ := fun j ↦ if j.val = 0 then c else a

theorem init231_def (k : ℕ) (a c : ℝ) :
    init231 k a c = fun j ↦ if j.val = 0 then c else a := rfl

/-- Final server configuration on `[a, c]` in Section 6.1.1: all `k` servers at `c`. -/
def fin231 (k : ℕ) (c : ℝ) : Fin k → ℝ := fun _ ↦ c

theorem fin231_def (k : ℕ) (c : ℝ) : fin231 k c = fun _ ↦ c := rfl

/-- Upper-bound function `g_k(n) = 4 k n^{1/k} + k(k - 1)` from Lemma `p:k-server-231-ub:ind2`. -/
noncomputable def g231Bound (k n : ℕ) : ℝ :=
  4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ)

theorem g231Bound_def (k n : ℕ) :
    g231Bound k n =
      4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) := rfl

/-- Upper-bound function `f_k(n, p) = 2k + 2(n/p) - 2 + φ_{g_{k-1}}(n, p)` from
Lemma `p:k-server-231-ub:ind1`. -/
noncomputable def f231Bound (k n p : ℕ) : ℝ :=
  2 * (k : ℝ) + 2 * ((n : ℝ) / (p : ℝ)) - 2 + phiWeightedBound (g231Bound (k - 1)) n p

theorem f231Bound_def (k n p : ℕ) :
    f231Bound k n p =
      2 * (k : ℝ) + 2 * ((n : ℝ) / (p : ℝ)) - 2 + phiWeightedBound (g231Bound (k - 1)) n p := rfl

private theorem g231Bound_nonneg (k n : ℕ) : 0 ≤ g231Bound k n := by
  dsimp only [g231Bound]; positivity

private theorem init231_mem_Icc {k : ℕ} {a c : ℝ} (hac : a ≤ c) (j : Fin k) :
    init231 k a c j ∈ Set.Icc a c := by
  dsimp only [init231]; split_ifs; exacts [⟨hac, le_rfl⟩, ⟨le_rfl, hac⟩]

private theorem shift_cost_init231_to_fin231 (k : ℕ) {a c : ℝ} (hac : a ≤ c) :
    (∑ j : Fin k, |fin231 k c j - init231 k a c j|) = ((k - 1 : ℕ) : ℝ) * (c - a) := by
  rcases k with _ | m
  · simp
  · rw [Fin.sum_univ_succ]
    have h0 : |fin231 (m + 1) c 0 - init231 (m + 1) a c 0| = 0 := by simp [fin231, init231]
    have htail : (∑ j : Fin m, |fin231 (m + 1) c j.succ - init231 (m + 1) a c j.succ|) =
        (m : ℝ) * (c - a) := by
      have heach : ∀ j : Fin m, |fin231 (m + 1) c j.succ - init231 (m + 1) a c j.succ| = c - a :=
        fun j ↦ by simp [fin231, init231, abs_of_nonneg (sub_nonneg.mpr hac)]
      rw [Finset.sum_congr rfl fun j _ ↦ heach j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h0, htail, zero_add]; push_cast; ring

private theorem shift_init231_endpoints (m : ℕ) (a : ℝ) {b c : ℝ} (hbc : b ≤ c) :
    (∑ j : Fin (m + 2), |init231 (m + 2) a b j - init231 (m + 2) a c j|) = c - b ∧
    (∑ j : Fin (m + 2), |init231 (m + 2) b c j - fin231 (m + 2) b j|) = c - b := by
  refine ⟨?_, ?_⟩ <;> rw [Fin.sum_univ_succ]
  · have h0 : |init231 (m + 2) a b 0 - init231 (m + 2) a c 0| = c - b := by
      simp only [init231, Fin.val_zero, ↓reduceIte]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hbc)]
    have hrest :
        (∑ j : Fin (m + 1), |init231 (m + 2) a b j.succ - init231 (m + 2) a c j.succ|) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [init231, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, sub_self, abs_zero]
    rw [h0, hrest, add_zero]
  · have h0 : |init231 (m + 2) b c 0 - fin231 (m + 2) b 0| = c - b := by
      simp only [init231, fin231, Fin.val_zero, ↓reduceIte]
      exact abs_of_nonneg (sub_nonneg.mpr hbc)
    have hrest :
        (∑ j : Fin (m + 1), |init231 (m + 2) b c j.succ - fin231 (m + 2) b j.succ|) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [init231, fin231, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        simp only [sub_self, abs_zero]
    rw [h0, hrest, add_zero]

theorem avoids231_concat_split {K n n₁ n₂ : ℕ} (hn : 1 + n₁ + n₂ = n)
    {a c : ℝ} {init mid fin : Fin K → ℝ} {X : Fin n → ℝ}
    {q₁ : Fin (n₁ + 1 + 1) → Fin K → ℝ}
    (hq₁ : ValidKServerScheduleOn K (n₁ + 1) a c init
      (Fin.cons (X ⟨0, by omega⟩) fun u : Fin n₁ ↦ X ⟨1 + u.val, by omega⟩) q₁)
    {q₂ : Fin (n₂ + 1) → Fin K → ℝ}
    (hq₂ : ValidKServerScheduleOn K n₂ a c mid
      (fun v : Fin n₂ ↦ X ⟨1 + n₁ + v.val, by omega⟩) q₂) :
    ∃ qFinal : Fin (n + 1) → Fin K → ℝ,
      ValidKServerScheduleOn K n a c init X qFinal ∧
      kServerScheduleCostTo K n qFinal fin ≤
        kServerScheduleCostTo K (n₁ + 1) q₁ mid + kServerScheduleCostTo K n₂ q₂ fin := by
  rcases validKServerScheduleOn_concat hq₁ hq₂ (fin := fin) with ⟨qComb, hqComb, hqComb_cost⟩
  have hn' : n₁ + 1 + n₂ = n := by omega
  have hX_split : ∀ i : Fin (n₁ + 1 + n₂),
      Fin.append (Fin.cons (X ⟨0, by omega⟩) fun u : Fin n₁ ↦ X ⟨1 + u.val, by omega⟩)
        (fun v : Fin n₂ ↦ X ⟨1 + n₁ + v.val, by omega⟩) i = X (i.cast hn') := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; rfl
    · by_cases hj : i.val - 1 < n₁
      · have hi' : i = Fin.castAdd n₂ ⟨i.val, by omega⟩ := by ext; simp
        conv_lhs => rw [hi', Fin.append_left]
        have hi1 : (⟨i.val, by omega⟩ : Fin (n₁ + 1)) =
            Fin.succ ⟨i.val - 1, hj⟩ := by ext; simp; omega
        rw [hi1, Fin.cons_succ]; congr 1; ext; dsimp; omega
      · have hj2 : i.val - (n₁ + 1) < n₂ := by omega
        have hi' : i = Fin.natAdd (n₁ + 1) ⟨i.val - (n₁ + 1), hj2⟩ := by ext; simp; omega
        conv_lhs => rw [hi', Fin.append_right]
        congr 1; ext; dsimp; omega
  rcases validKServerScheduleOn_congr_len hn' hX_split ⟨qComb, hqComb, le_rfl⟩ with
    ⟨qFinal, hqFinal, hqFinal_cost⟩
  exact ⟨qFinal, hqFinal, le_trans hqFinal_cost hqComb_cost⟩

private theorem exists_kServerScheduleOn_avoids231_of_thresh_step {m p : ℕ} (hp : 1 ≤ p)
    (ih_k : ∀ {n : ℕ} {a b : ℝ}, a ≤ b → ∀ {X : Fin n → ℝ},
      (∀ i, X i ∈ Set.Icc a b) → SeqAvoidsPattern X pattern231 →
      ∃ q : Fin (n + 1) → Fin (m + 1) → ℝ,
        ValidKServerScheduleOn (m + 1) n a b (init231 (m + 1) a b) X q ∧
        kServerScheduleCostTo (m + 1) n q (fin231 (m + 1) b) ≤
          (b - a) * g231Bound (m + 1) n) :
    ∀ {n : ℕ} {a c : ℝ}, a ≤ c → ∀ {X : Fin n → ℝ},
      (∀ i, X i ∈ Set.Icc a c) → SeqAvoidsPattern X pattern231 →
      ∃ q : Fin (n + 1) → Fin (m + 2) → ℝ,
        ValidKServerScheduleOn (m + 2) n a c (init231 (m + 2) a c) X q ∧
        kServerScheduleCostTo (m + 2) n q (fin231 (m + 2) c) ≤
          (c - a) * f231Bound (m + 2) n p := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro a c hac X hX01 hX231
    rcases n with _ | r
    · refine ⟨fun _ ↦ init231 (m + 2) a c,
        validKServerScheduleOn_zero (init231_mem_Icc hac) X, ?_⟩
      rw [kServerScheduleCostTo_def, kServerScheduleCost_def]
      rw [Fin.sum_univ_zero, zero_add, shift_cost_init231_to_fin231 (m + 2) hac]
      have hphi0 : 0 ≤ phiWeightedBound (g231Bound (m + 1)) 0 p :=
        le_trans (g231Bound_nonneg (m + 1) 0) (le_phiWeightedBound_self _ (Nat.zero_le p))
      have hf0 : ((m + 2 - 1 : ℕ) : ℝ) ≤ f231Bound (m + 2) 0 p := by
        dsimp only [f231Bound]; simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
        push_cast; linarith
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hf0 (sub_nonneg.mpr hac)
    · rcases eq_or_lt_of_le hac with rfl | hac_lt
      · refine ⟨fun _ ↦ init231 (m + 2) a a,
          ⟨rfl, fun _ j ↦ init231_mem_Icc le_rfl j,
            fun i ↦ ⟨0, by have := le_antisymm (hX01 i).2 (hX01 i).1; simp [init231, this]⟩⟩,
          by simp [kServerScheduleCostTo_def, kServerScheduleCost_def, init231, fin231]⟩
      · have hca_pos : 0 < c - a := sub_pos.mpr hac_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        rcases exists_decomp_of_avoids_231 hX231 with
          ⟨n₁, n₂, hn_eq, hX₁_le, hX₂_ge, hX₁_av, hX₂_av⟩
        let b : ℝ := X 0; have hb_mem : b ∈ Set.Icc a c := hX01 0
        let X₁ : Fin n₁ → ℝ := fun u ↦ X ⟨1 + u.val, by omega⟩
        let X₂ : Fin n₂ → ℝ := fun v ↦ X ⟨1 + n₁ + v.val, by omega⟩
        have hX₁_mem : ∀ u : Fin n₁, X₁ u ∈ Set.Icc a b := fun u ↦ ⟨(hX01 _).1, hX₁_le u⟩
        have hX₂_mem : ∀ v : Fin n₂, X₂ v ∈ Set.Icc b c := fun v ↦ ⟨hX₂_ge v, (hX01 _).2⟩
        let w₁ : ℝ := (b - a) / (c - a); let w₂ : ℝ := (c - b) / (c - a)
        have hw₁_nonneg : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hb_mem.1) (le_of_lt hca_pos)
        have hw₂_nonneg : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hb_mem.2) (le_of_lt hca_pos)
        have hw_sum : w₁ + w₂ = 1 := by
          dsimp only [w₁, w₂]
          rw [← add_div, add_comm (b - a), sub_add_sub_cancel, div_self (ne_of_gt hca_pos)]
        have hba_eq : b - a = w₁ * (c - a) := by
          dsimp only [w₁]; rw [div_mul_cancel₀ _ (ne_of_gt hca_pos)]
        have hcb_eq : c - b = w₂ * (c - a) := by
          dsimp only [w₂]; rw [div_mul_cancel₀ _ (ne_of_gt hca_pos)]
        have hconv := phiWeightedBound_convex_comb (g231Bound (m + 1))
          (n₁ := n₁) (n₂ := n₂) (n := n₁ + n₂) (Or.inr hp) (Or.inr hp)
          hw₁_nonneg hw₂_nonneg hw_sum rfl
        have hmono := phiWeightedBound_mono_n (g231Bound (m + 1))
          (n₁ := n₁ + n₂) (n₂ := r + 1) (by omega) hp
        rcases ih_n n₂ (by omega) hb_mem.2 hX₂_mem hX₂_av with ⟨q₂, hq₂, hq₂_cost⟩
        have hq₂_ac : ValidKServerScheduleOn (m + 2) n₂ a c (init231 (m + 2) b c) X₂ q₂ :=
          ⟨hq₂.1, fun i j ↦ ⟨le_trans hb_mem.1 (hq₂.2.1 i j).1, (hq₂.2.1 i j).2⟩, hq₂.2.2⟩
        by_cases hn₁_le : n₁ ≤ p
        · rcases ih_k hb_mem.1 hX₁_mem hX₁_av with ⟨q₁, hq₁, hq₁_cost⟩
          let init₁ : Fin (m + 2) → ℝ := fun j ↦
            if j.val = 0 then c else if j.val = 1 then b else a
          let emb : Fin (m + 1) ↪ Fin (m + 2) :=
            ⟨fun s ↦ ⟨s.val + 1, by omega⟩,
              fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
          have hq₁_ac : ValidKServerScheduleOn (m + 1) n₁ a c (fun s ↦ init₁ (emb s)) X₁ q₁ :=
            ⟨funext fun s ↦ by
                have hs0 : init₁ (emb s) = init231 (m + 1) a b s := by
                  change (if s.val + 1 = 0 then c else if s.val + 1 = 1 then b else a) =
                    if s.val = 0 then b else a
                  by_cases hs : s.val = 0 <;> simp [hs]
                rw [hs0]; exact congrFun hq₁.1 s,
              fun i s ↦ ⟨(hq₁.2.1 i s).1, le_trans (hq₁.2.1 i s).2 hb_mem.2⟩, hq₁.2.2⟩
          rcases validKServerScheduleOn_embed_servers emb (fin := init231 (m + 2) b c)
              (fun j ↦ by
                dsimp only [init₁]; split_ifs; exacts [⟨hac, le_rfl⟩, hb_mem, ⟨le_rfl, hac⟩])
              (fun j hj ↦ by
                have hj0 : j.val = 0 := by
                  by_contra hne
                  refine hj ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
                  change (j.val - 1) + 1 = j.val
                  omega
                have hj_eq : j = 0 := Fin.ext hj0
                simp [init231, init₁, hj_eq]) hq₁_ac with ⟨q₁', hq₁', hq₁'_cost⟩
          have hfin_emb : (fun s : Fin (m + 1) ↦ init231 (m + 2) b c (emb s)) =
              fin231 (m + 1) b := by
            ext s; change (if s.val + 1 = 0 then c else b) = b; simp
          rw [hfin_emb] at hq₁'_cost
          rcases validKServerScheduleOn_prepend (init := init231 (m + 2) a c)
              (init₁ := init₁) (fin := init231 (m + 2) b c) (x₀ := b)
              (init231_mem_Icc hac) ⟨⟨1, by omega⟩, by simp [init₁]⟩ hq₁' with
            ⟨hq₀₁, hq₀₁_cost⟩
          have hshift₁ : (∑ j : Fin (m + 2), |init₁ j - init231 (m + 2) a c j|) = b - a := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            have h0 : |init₁ 0 - init231 (m + 2) a c 0| = 0 := by simp [init₁, init231]
            have h1 :
                |init₁ (0 : Fin (m + 1)).succ - init231 (m + 2) a c (0 : Fin (m + 1)).succ| =
                  b - a := by
              simp [init₁, init231, abs_of_nonneg (sub_nonneg.mpr hb_mem.1)]
            have hrest :
                (∑ j : Fin m, |init₁ j.succ.succ - init231 (m + 2) a c j.succ.succ|) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by simp [init₁, init231]
            rw [h0, h1, hrest, zero_add, add_zero]
          rcases avoids231_concat_split hn_eq hq₀₁ hq₂_ac with ⟨qFinal, hqFinal, hqFinal_cost⟩
          refine ⟨qFinal, hqFinal, ?_⟩
          have hphi₁ := le_phiWeightedBound_self (g231Bound (m + 1)) hn₁_le
          have hn₂_div : (n₂ : ℝ) / (p : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n₂ ≤ r + 1))
              (le_of_lt hp_pos)
          have hw₁_le1 : w₁ ≤ 1 := by linarith
          have hw₂_le1 : w₂ ≤ 1 := by linarith
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have halg : w₁ + w₁ * g231Bound (m + 1) n₁ + w₂ * f231Bound (m + 2) n₂ p ≤
              f231Bound (m + 2) (r + 1) p := by
            have h1 := mul_le_mul_of_nonneg_left hphi₁ hw₁_nonneg
            have h2 := mul_le_mul_of_nonneg_right hw₂_le1
              (show (0 : ℝ) ≤ 2 * ((n₂ : ℝ) / (p : ℝ)) by positivity)
            have hsub1 : m + 2 - 1 = m + 1 := by omega
            have hconst_w : w₁ + w₂ * (2 * ((m : ℝ) + 2) - 2) ≤ 2 * ((m : ℝ) + 2) - 2 := by
              nlinarith
            dsimp only [f231Bound] at hq₂_cost ⊢; rw [hsub1] at hq₂_cost ⊢
            push_cast at hn₂_div h2 ⊢
            have hexp :
                w₂ * (2 * ((m : ℝ) + 2) + 2 * ((n₂ : ℝ) / (p : ℝ)) - 2 +
                  phiWeightedBound (g231Bound (m + 1)) n₂ p) =
                w₂ * (2 * ((m : ℝ) + 2) - 2) + w₂ * (2 * ((n₂ : ℝ) / (p : ℝ))) +
                  w₂ * phiWeightedBound (g231Bound (m + 1)) n₂ p := by ring
            linarith
          calc kServerScheduleCostTo (m + 2) (r + 1) qFinal (fin231 (m + 2) c)
            _ ≤ (b - a) + (b - a) * g231Bound (m + 1) n₁ +
                  (c - b) * f231Bound (m + 2) n₂ p := by linarith
            _ = (c - a) * (w₁ + w₁ * g231Bound (m + 1) n₁ +
                  w₂ * f231Bound (m + 2) n₂ p) := by
                rw [hba_eq, hcb_eq]; ring
            _ ≤ (c - a) * f231Bound (m + 2) (r + 1) p :=
                mul_le_mul_of_nonneg_left halg (le_of_lt hca_pos)
        · have hp_lt_n₁ : p < n₁ := Nat.lt_of_not_ge hn₁_le
          rcases ih_n n₁ (by omega) hb_mem.1 hX₁_mem hX₁_av with ⟨q₁, hq₁, hq₁_cost⟩
          have hq₁_ac : ValidKServerScheduleOn (m + 2) n₁ a c (init231 (m + 2) a b) X₁ q₁ :=
            ⟨hq₁.1, fun i j ↦ ⟨(hq₁.2.1 i j).1, le_trans (hq₁.2.1 i j).2 hb_mem.2⟩, hq₁.2.2⟩
          let q₀₁ : Fin (n₁ + 1 + 1) → Fin (m + 2) → ℝ :=
            Fin.cons (init231 (m + 2) a c) q₁
          obtain ⟨hq₀₁, hq₀₁_cost⟩ := validKServerScheduleOn_prepend
              (init := init231 (m + 2) a c)
              (init₁ := init231 (m + 2) a b) (fin := fin231 (m + 2) b) (x₀ := b)
              (init231_mem_Icc hac) ⟨0, by simp [init231]⟩ hq₁_ac
          obtain ⟨hshift_pre, hshift_post⟩ := shift_init231_endpoints m a hb_mem.2
          have hq₀₁_mid :=
            validKServerScheduleOn_change_fin q₀₁ (fin231 (m + 2) b) (init231 (m + 2) b c)
          rcases avoids231_concat_split hn_eq hq₀₁ hq₂_ac with ⟨qFinal, hqFinal, hqFinal_cost⟩
          refine ⟨qFinal, hqFinal, ?_⟩
          have hw₁_le1 : w₁ ≤ 1 := by linarith
          have hw₂_le1 : w₂ ≤ 1 := by linarith
          have hn₁_ge1 : (1 : ℝ) ≤ (n₁ : ℝ) / (p : ℝ) := by
            rw [one_le_div hp_pos]; exact_mod_cast le_of_lt hp_lt_n₁
          have hn₁₂_div :
              (n₁ : ℝ) / (p : ℝ) + (n₂ : ℝ) / (p : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (p : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right
              (by exact_mod_cast (by omega : n₁ + n₂ ≤ r + 1)) (le_of_lt hp_pos)
          have halg : 2 * w₂ + w₁ * f231Bound (m + 2) n₁ p + w₂ * f231Bound (m + 2) n₂ p ≤
              f231Bound (m + 2) (r + 1) p := by
            have h1 := mul_le_mul_of_nonneg_right hw₁_le1
              (show (0 : ℝ) ≤ 2 * ((n₁ : ℝ) / (p : ℝ)) - 2 by linarith)
            have h2 := mul_le_mul_of_nonneg_right hw₂_le1
              (show (0 : ℝ) ≤ 2 * ((n₂ : ℝ) / (p : ℝ)) by positivity)
            have hsub1 : m + 2 - 1 = m + 1 := by omega
            dsimp only [f231Bound] at hq₁_cost hq₂_cost ⊢; rw [hsub1] at hq₁_cost hq₂_cost ⊢
            nlinarith
          calc kServerScheduleCostTo (m + 2) (r + 1) qFinal (fin231 (m + 2) c)
            _ ≤ 2 * (c - b) + (b - a) * f231Bound (m + 2) n₁ p +
                  (c - b) * f231Bound (m + 2) n₂ p := by linarith
            _ = (c - a) * (2 * w₂ + w₁ * f231Bound (m + 2) n₁ p +
                  w₂ * f231Bound (m + 2) n₂ p) := by
                rw [hba_eq, hcb_eq]; ring
            _ ≤ (c - a) * f231Bound (m + 2) (r + 1) p :=
                mul_le_mul_of_nonneg_left halg (le_of_lt hca_pos)

/-- **Lemma `p:k-server-231-ub:ind2`** (interval schedule version): for `1 ≤ k`, `a ≤ c`, and any
`231`-avoiding sequence `X : Fin n → ℝ` in `[a, c]^n`, there exists a `k`-server schedule from
`init231 k a c` to `fin231 k c` of cost at most `(c - a) * (4 k n^{1/k} + k(k - 1))`. -/
theorem exists_kServerScheduleOn_avoids231 {k n : ℕ} (hk : 1 ≤ k) {a c : ℝ} (hac : a ≤ c)
    {X : Fin n → ℝ} (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a c)
    (hX231 : SeqAvoidsPattern X pattern231) :
    ∃ q : Fin (n + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k n a c (init231 k a c) X q ∧
      kServerScheduleCostTo k n q (fin231 k c) ≤ (c - a) * g231Bound k n := by
  induction k generalizing n a c with
  | zero => omega
  | succ k' ih =>
    rcases k' with _ | m
    · rcases n with _ | r
      · refine ⟨fun _ ↦ init231 1 a c, validKServerScheduleOn_zero (init231_mem_Icc hac) X, ?_⟩
        simp [kServerScheduleCostTo_def, kServerScheduleCost_def, init231, fin231, g231Bound_def]
      · rcases validKServerScheduleOn_one_server (n := r + 1) (a := a) (b := c)
            (init := init231 1 a c) (fin := fin231 1 c)
            (init231_mem_Icc hac 0) ⟨hac, le_rfl⟩ hX01 with ⟨q, hq, hcost⟩
        refine ⟨q, hq, ?_⟩
        have hg1 : (((r + 1 : ℕ) : ℝ) + 1) * (c - a) ≤ (c - a) * g231Bound 1 (r + 1) := by
          dsimp only [g231Bound]; simp only [Nat.cast_one, div_one, Real.rpow_one, Nat.sub_self,
            Nat.cast_zero, mul_zero, add_zero]
          have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          nlinarith [sub_nonneg.mpr hac]
        exact le_trans hcost hg1
    · rcases n with _ | r
      · refine ⟨fun _ ↦ init231 (m + 2) a c,
          validKServerScheduleOn_zero (init231_mem_Icc hac) X, ?_⟩
        rw [kServerScheduleCostTo_def, kServerScheduleCost_def]
        rw [Fin.sum_univ_zero, zero_add, shift_cost_init231_to_fin231 (m + 2) hac]
        have hg0 : ((m + 2 - 1 : ℕ) : ℝ) ≤ g231Bound (m + 2) 0 := by
          dsimp only [g231Bound]; rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
          have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
          nlinarith
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg0 (sub_nonneg.mpr hac)
      · obtain ⟨hp1, hp_rpow_le, hN_div_p⟩ := floor_rpow_ratio_bounds m r
        set N : ℝ := ((r + 1 : ℕ) : ℝ)
        set p : ℕ := ⌊N ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))⌋₊
        rcases exists_kServerScheduleOn_avoids231_of_thresh_step hp1 (ih (Nat.succ_pos m))
            hac hX01 hX231 with ⟨q, hq, hcost⟩
        refine ⟨q, hq, ?_⟩
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hphi_le : phiWeightedBound (g231Bound (m + 1)) (r + 1) p ≤
            4 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) +
              ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1 : ℕ) : ℝ) :=
          phiWeightedBound_le_rpow (Or.inr hp1) (by positivity)
            (by rw [div_le_one hm1_pos]; exact_mod_cast Nat.le_add_left 1 m)
            (by positivity) (fun _ _ ↦ le_rfl)
        have hf_le_g : f231Bound (m + 2) (r + 1) p ≤ g231Bound (m + 2) (r + 1) := by
          have hsub1 : m + 2 - 1 = m + 1 := by omega
          have hsub0 : m + 1 - 1 = m := by omega
          rw [hsub0] at hphi_le
          dsimp only [f231Bound, g231Bound]; rw [hsub1]
          have h4 := mul_le_mul_of_nonneg_left hp_rpow_le
            (show (0 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) by positivity)
          have hquad : 2 * ((m + 2 : ℕ) : ℝ) - 2 + ((m + 1 : ℕ) : ℝ) * (m : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          have hlin : 4 * N ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) +
              4 * ((m + 1 : ℕ) : ℝ) * N ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) =
              4 * ((m + 2 : ℕ) : ℝ) * N ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by push_cast; ring
          linarith
        exact le_trans hcost (mul_le_mul_of_nonneg_left hf_le_g (sub_nonneg.mpr hac))

/-- **Lemma `p:k-server-231-ub:ind1`**: for `2 ≤ k`, `1 ≤ p`, `a ≤ c`, and any `231`-avoiding
sequence `X : Fin n → ℝ` in `[a, c]^n`, there exists a `k`-server schedule of cost at most
`(c - a) * f_k(n, p)`. -/
theorem exists_kServerScheduleOn_avoids231_of_thresh {k n p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    {a c : ℝ} (hac : a ≤ c) {X : Fin n → ℝ} (hX01 : ∀ i : Fin n, X i ∈ Set.Icc a c)
    (hX231 : SeqAvoidsPattern X pattern231) :
    ∃ q : Fin (n + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k n a c (init231 k a c) X q ∧
      kServerScheduleCostTo k n q (fin231 k c) ≤ (c - a) * f231Bound k n p := by
  rcases k with _ | _ | m
  · omega
  · omega
  · exact exists_kServerScheduleOn_avoids231_of_thresh_step hp
      (exists_kServerScheduleOn_avoids231 (Nat.succ_pos m)) hac hX01 hX231

/-- **Theorem `p:k-server-231-ub`** (`231`-avoiding upper bound): for `1 ≤ k` and any
`231`-avoiding request sequence `X : Fin n → ℝ` in `[0, 1]^n`,
`OPT_k(X) ≤ 4 k n^{1/k} + k(k - 1) + 1` (accounting for the initial unit shift from `0^k` to
`init231 k 0 1`). -/
theorem kServerOpt_le_of_avoids231 {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hX231 : SeqAvoidsPattern X pattern231) :
    kServerOpt k n X ≤
      4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) + 1 := by
  rcases exists_kServerScheduleOn_avoids231 hk zero_le_one hX01 hX231 with ⟨q, hq, hcost⟩
  rcases validKServerScheduleOn_change_init (init := fun _ ↦ 0)
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hq (fin := fin231 k 1) with ⟨p, hp, hp_cost⟩
  have hshift : (∑ j : Fin k, |init231 k 0 1 j - 0|) = 1 := by
    rcases k with _ | m
    · omega
    · rw [Fin.sum_univ_succ]; simp [init231]
  have hopt := kServerOpt_le_of_on_unit (fin231 k 1) hp
  dsimp only [g231Bound] at hcost
  rw [sub_zero, one_mul] at hcost
  linarith

private theorem seqAvoidsPattern_compl_of_avoids213 {n : ℕ} {X : Fin n → ℝ}
    (hX : SeqAvoidsPattern X pattern213) : SeqAvoidsPattern (fun i ↦ 1 - X i) pattern231 := by
  rintro ⟨ι, hι⟩; apply hX; refine ⟨ι, fun a b ↦ ?_⟩
  have h1 := hι b a
  have hp : pattern213 a < pattern213 b ↔ pattern231 b < pattern231 a := by
    fin_cases a <;> fin_cases b <;> decide
  rw [hp, ← h1]; constructor <;> intro h <;> linarith

private theorem seqAvoidsPattern_rev_of_avoids132 {n : ℕ} {X : Fin n → ℝ}
    (hX : SeqAvoidsPattern X pattern132) : SeqAvoidsPattern (fun i ↦ X i.rev) pattern231 := by
  rintro ⟨ι, hι⟩; apply hX
  let ι' : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (fun a : Fin 3 ↦ (ι a.rev).rev)
    (fun a b h ↦ Fin.rev_lt_rev.mpr (ι.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr h)))
  refine ⟨ι', fun a b ↦ ?_⟩
  have h1 := hι a.rev b.rev
  have hp : pattern132 a < pattern132 b ↔ pattern231 a.rev < pattern231 b.rev := by
    fin_cases a <;> fin_cases b <;> decide
  change X (ι a.rev).rev < X (ι b.rev).rev ↔ _; rw [hp, ← h1]

private theorem seqAvoidsPattern_compl_rev_of_avoids312 {n : ℕ} {X : Fin n → ℝ}
    (hX : SeqAvoidsPattern X pattern312) :
    SeqAvoidsPattern (fun i ↦ 1 - X i.rev) pattern231 := by
  have h132 : SeqAvoidsPattern (fun i ↦ 1 - X i) pattern132 := by
    rintro ⟨ι, hι⟩; apply hX; refine ⟨ι, fun a b ↦ ?_⟩
    have h1 := hι b a
    have hp : pattern312 a < pattern312 b ↔ pattern132 b < pattern132 a := by
      fin_cases a <;> fin_cases b <;> decide
    rw [hp, ← h1]; constructor <;> intro h <;> linarith
  exact seqAvoidsPattern_rev_of_avoids132 h132

/-- Symmetric upper bound for `213`-avoiding inputs via value complementation. -/
theorem kServerOpt_le_of_avoids213 {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hX213 : SeqAvoidsPattern X pattern213) :
    kServerOpt k n X ≤
      4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) +
        (k : ℝ) + 1 := by
  have hXc01 : ∀ i : Fin n, 1 - X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hX01 i).2], by linarith [(hX01 i).1]⟩
  have hcompl := kServerOpt_compl hk hXc01
  have hcc : (fun i : Fin n ↦ 1 - (1 - X i)) = X := funext fun i ↦ by ring
  rw [hcc] at hcompl
  linarith [kServerOpt_le_of_avoids231 hk hXc01 (seqAvoidsPattern_compl_of_avoids213 hX213)]

/-- Symmetric upper bound for `132`-avoiding inputs via sequence reversal. -/
theorem kServerOpt_le_of_avoids132 {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hX132 : SeqAvoidsPattern X pattern132) :
    kServerOpt k n X ≤
      4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) +
        (k : ℝ) + 1 := by
  have hrev := kServerOpt_rev hk (fun i ↦ hX01 i.rev)
  have hrr : (fun i : Fin n ↦ X i.rev.rev) = X := funext fun i ↦ by simp
  rw [hrr] at hrev
  linarith [kServerOpt_le_of_avoids231 hk (fun i ↦ hX01 i.rev)
    (seqAvoidsPattern_rev_of_avoids132 hX132)]

/-- Symmetric upper bound for `312`-avoiding inputs via complement and reversal. -/
theorem kServerOpt_le_of_avoids312 {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hX312 : SeqAvoidsPattern X pattern312) :
    kServerOpt k n X ≤
      4 * (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) +
        2 * (k : ℝ) + 1 := by
  have hXc01 : ∀ i : Fin n, 1 - X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hX01 i).2], by linarith [(hX01 i).1]⟩
  have hXcr01 : ∀ i : Fin n, 1 - X i.rev ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hXc01 i.rev
  have hrev := kServerOpt_rev hk hXcr01
  have hrr : (fun i : Fin n ↦ 1 - X i.rev.rev) = fun i ↦ 1 - X i := funext fun i ↦ by simp
  rw [hrr] at hrev
  have hcompl := kServerOpt_compl hk hXc01
  have hcc : (fun i : Fin n ↦ 1 - (1 - X i)) = X := funext fun i ↦ by ring
  rw [hcc] at hcompl
  have hsub := kServerOpt_le_of_avoids231 hk hXcr01
    (seqAvoidsPattern_compl_rev_of_avoids312 hX312)
  linarith

end Papers.arxiv_2310_04236

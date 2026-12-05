module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.TJModel.BlockFlavor

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Appendix C Subgraph Casimir Lower Bound for `N` or `N + 1` Fermions

This module proves the Appendix C Casimir eigenvalue lower bound (Eq. (19)) of
`arXiv:2307.09500v1` for both `N` and `N + 1` fermions in an `(N + 1)`-site subgraph block `B`:

1. **Highest-weight Casimir inequality on `(N + 1)`-occupied blocks**: proves via
   `antitone_peel_sq_bound` and `partition_casimir_ineq` that every nonzero eigenspace of
   `blockCasimirOp gen B` on `fullBlockSubspace V N B` has eigenvalue `≥ (N^2 - 1)/(2N)`.
2. **Full Appendix C lower bound and uniform Heisenberg bound**: proves
   `blockCasimirOp_lower_bound_of_card_eq_succ`, `blockCasimirDiffOp_lower_bound_of_card_eq_succ`,
   `blockCasimirDiffOp_lower_bound` (Eq. (19)), and `block_heisenberg_casimir_lower_bound`
   (Eq. (20)).

## Main declarations

* `blockCasimirOp_lower_bound_of_card_eq_succ`: lower bound `((N^2 - 1)/(2N)) ⟨ψ | ψ⟩` on
  `(N + 1)`-fermion states in `B`.
* `blockCasimirDiffOp_lower_bound_of_card_eq_succ`: Eq. (19) bound on `(N + 1)`-fermion states.
* `blockCasimirDiffOp_lower_bound`: Appendix C lower bound `-(N^2 - 1)/2` for `N` or `N + 1`
  fermions (Eq. (19)).
* `block_heisenberg_casimir_lower_bound`: Appendix C lower bound `-(N^2 - 1) J_s / 4` on the
  uniform subgraph Heisenberg Hamiltonian.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`),
  Appendix  (Eq. (19), lines 512–525) and Section
  (Eqs. (17)–(20)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

section AppendixCBounds

variable {V : Type*} {N : ℕ}

private lemma filter_lt_card {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) < k)).card = k := by
  trans (Finset.range k).card
  · refine Finset.card_bij (fun x _ ↦ (x : ℕ))
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  · exact Finset.card_range k

private lemma filter_ge_one_iff_lt_card {m : ℕ} (r : Fin m → ℕ)
    (hr_anti : ∀ a b : Fin m, a < b → r b ≤ r a) (a : Fin m) :
    1 ≤ r a ↔ (a : ℕ) < (Finset.univ.filter fun x : Fin m ↦ 1 ≤ r x).card := by
  let k : ℕ := (Finset.univ.filter fun x : Fin m ↦ 1 ≤ r x).card
  have hk_le : k ≤ m := by
    simpa [k] using Finset.card_le_univ (Finset.univ.filter fun x : Fin m ↦ 1 ≤ r x)
  have hsub : Finset.univ.filter (fun x : Fin m ↦ 1 ≤ r x) =
      Finset.univ.filter (fun x : Fin m ↦ (x : ℕ) < k) := by
    by_contra hne
    have hmono : ∀ x y : Fin m, 1 ≤ r x → y ≤ x → 1 ≤ r y := fun x y hx hyx ↦ by
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact hx
      · exact le_trans hx (hr_anti y x hlt)
    have hmem : ∀ x : Fin m, 1 ≤ r x →
        (Finset.univ.filter fun y : Fin m ↦ y ≤ x) ⊆
        Finset.univ.filter fun y : Fin m ↦ 1 ≤ r y := fun x hx y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hmono x y hx (Finset.mem_filter.mp hy).2⟩
    have hcard_le : ∀ x : Fin m, 1 ≤ r x → (x : ℕ) + 1 ≤ k := fun x hx ↦ by
      have hle := Finset.card_le_card (hmem x hx)
      have hcx : (Finset.univ.filter fun y : Fin m ↦ y ≤ x).card = (x : ℕ) + 1 := by
        trans (Finset.range ((x : ℕ) + 1)).card
        · refine Finset.card_bij (fun y _ ↦ (y : ℕ))
            (fun y hy ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj)
              (Nat.succ_le_of_lt x.isLt)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩, rfl⟩)
        · exact Finset.card_range _
      omega
    have hsub1 : (Finset.univ.filter fun x : Fin m ↦ 1 ≤ r x) ⊆
        Finset.univ.filter fun x : Fin m ↦ (x : ℕ) < k := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        Nat.lt_of_succ_le (hcard_le x (Finset.mem_filter.mp hx).2)⟩
    exact hne (Finset.eq_of_subset_of_card_le hsub1 (by rw [filter_lt_card hk_le]))
  have hmem := Finset.ext_iff.mp hsub a
  simpa [k] using hmem

private lemma sum_head_fin {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ (a : ℕ) < m), f a) =
      ∑ a : Fin m, f ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm⟩ := by
  symm
  refine Finset.sum_bij (fun (a : Fin m) _ ↦ (⟨(a : ℕ), lt_of_lt_of_le a.isLt hm⟩ : Fin n))
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
    (fun a b _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun a ha ↦ ⟨⟨(a : ℕ), (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma antitone_peel_sq_bound (m : ℕ) : ∀ (S : ℕ) (r : Fin m → ℕ),
    (∀ a b : Fin m, a < b → r b ≤ r a) → ∑ a : Fin m, r a = S →
    ∑ a : Fin m, (2 * (a : ℕ) + 1) * r a ≤ S ^ 2 := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro r hr_anti hS
    cases S with
    | zero =>
      have hz : ∀ a : Fin m, r a = 0 := fun a ↦
        Nat.eq_zero_of_le_zero (hS ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ a))
      simp [hz]
    | succ s =>
      let k : ℕ := (Finset.univ.filter fun a : Fin m ↦ 1 ≤ r a).card
      have hk_le : k ≤ m := by
        simpa [k] using Finset.card_le_univ (Finset.univ.filter fun a : Fin m ↦ 1 ≤ r a)
      have hk_pos : 1 ≤ k := by
        have hne : ∃ a : Fin m, 1 ≤ r a := by
          by_contra hall
          push Not at hall
          have hz : ∑ a : Fin m, r a = 0 := Finset.sum_eq_zero fun a _ ↦ by
            have := hall a; omega
          omega
        obtain ⟨a, ha⟩ := hne
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      have hk_iff : ∀ a : Fin m, 1 ≤ r a ↔ (a : ℕ) < k :=
        filter_ge_one_iff_lt_card r hr_anti
      let r' : Fin m → ℕ := fun a ↦ r a - 1
      have hr'_anti : ∀ a b : Fin m, a < b → r' b ≤ r' a := fun a b hab ↦
        Nat.sub_le_sub_right (hr_anti a b hab) 1
      have hr_split : ∀ a : Fin m, r a = r' a + if (a : ℕ) < k then 1 else 0 := fun a ↦ by
        by_cases ha : (a : ℕ) < k
        · have h1 : 1 ≤ r a := (hk_iff a).mpr ha
          simp [r', ha]; omega
        · have h0 : r a = 0 := by
            have := (hk_iff a).not.mpr ha
            omega
          simp [r', ha, h0]
      have hsum_split : s + 1 = (∑ a : Fin m, r' a) + k := by
        calc s + 1 = ∑ a : Fin m, r a := hS.symm
          _ = ∑ a : Fin m, (r' a + if (a : ℕ) < k then 1 else 0) :=
            Finset.sum_congr rfl fun a _ ↦ hr_split a
          _ = (∑ a : Fin m, r' a) + ∑ a : Fin m, (if (a : ℕ) < k then 1 else 0) :=
            Finset.sum_add_distrib
          _ = (∑ a : Fin m, r' a) + k := by
            congr 1
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, filter_lt_card hk_le]
      have hS'_lt : ∑ a : Fin m, r' a < s + 1 := by omega
      have hih := ih (∑ a : Fin m, r' a) hS'_lt r' hr'_anti rfl
      have hpeel : ∑ a : Fin m, (2 * (a : ℕ) + 1) * (if (a : ℕ) < k then 1 else 0) = k ^ 2 := by
        have hsum_k : (∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ (a : ℕ) < k),
            (2 * (a : ℕ) + 1)) = ∑ j ∈ Finset.range k, (2 * j + 1) := by
          refine Finset.sum_bij (fun a _ ↦ (a : ℕ))
            (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        have hrange_sq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * j + 1) = n ^ 2 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
        calc ∑ a : Fin m, (2 * (a : ℕ) + 1) * (if (a : ℕ) < k then 1 else 0)
            = ∑ a : Fin m, if (a : ℕ) < k then (2 * (a : ℕ) + 1) else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
          _ = ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ (a : ℕ) < k), (2 * (a : ℕ) + 1) := by
              rw [Finset.sum_filter]
          _ = ∑ j ∈ Finset.range k, (2 * j + 1) := hsum_k
          _ = k ^ 2 := hrange_sq k
      calc ∑ a : Fin m, (2 * (a : ℕ) + 1) * r a
          = ∑ a : Fin m, (2 * (a : ℕ) + 1) * (r' a + if (a : ℕ) < k then 1 else 0) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hr_split a]
        _ = (∑ a : Fin m, (2 * (a : ℕ) + 1) * r' a) +
              ∑ a : Fin m, (2 * (a : ℕ) + 1) * (if (a : ℕ) < k then 1 else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ (∑ a : Fin m, r' a) ^ 2 + k ^ 2 := Nat.add_le_add hih (le_of_eq hpeel)
        _ ≤ (∑ a : Fin m, r' a + k) ^ 2 := by
            have : (∑ a : Fin m, r' a + k) ^ 2 =
                (∑ a : Fin m, r' a) ^ 2 + 2 * (∑ a : Fin m, r' a) * k + k ^ 2 := by ring
            omega
        _ = (s + 1) ^ 2 := by rw [← hsum_split]

private lemma partition_casimir_ineq (N : ℕ) (hN : 1 ≤ N) (w : Fin N → ℕ)
    (hw_anti : ∀ a b : Fin N, a < b → w b ≤ w a) (hw_sum : ∑ a : Fin N, w a = N + 1) :
    ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)) ≤
      (1 / 2 : ℝ) * ((∑ a : Fin N, ((w a : ℝ) ^ 2)) +
        ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          ((w a : ℝ) - (w b : ℝ))) -
      ((N : ℝ) + 1) ^ 2 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have h0_ge_2 : 2 ≤ w ⟨0, hN⟩ := by
    by_contra hlt
    have hw0 : w ⟨0, hN⟩ ≤ 1 := by omega
    have hall : ∀ a : Fin N, w a ≤ 1 := fun a ↦ by
      rcases eq_or_ne a ⟨0, hN⟩ with rfl | hne
      · exact hw0
      · have hpos : (⟨0, hN⟩ : Fin N) < a :=
          Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.zero_le _) (fun h ↦ hne (Fin.ext h.symm)))
        exact le_trans (hw_anti ⟨0, hN⟩ a hpos) hw0
    have hle : ∑ a : Fin N, w a ≤ ∑ _ : Fin N, (1 : ℕ) := Finset.sum_le_sum fun a _ ↦ hall a
    simp [hw_sum] at hle
  have hpair_eq : (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
      ((w a : ℝ) - (w b : ℝ))) =
      ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) := by
    simp_rw [Finset.sum_sub_distrib]
    have hs1 : (∑ a : Fin N, ∑ _ ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), (w a : ℝ)) =
        ∑ a : Fin N, (((N : ℝ) - 1 - (a : ℝ)) * (w a : ℝ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun b : Fin N ↦ a < b)).card = N - 1 - (a : ℕ) := by
        rw [← Finset.card_range (N - 1 - (a : ℕ))]
        refine Finset.card_bij (fun b _ ↦ (b : ℕ) - ((a : ℕ) + 1)) ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_range]; have h := (Finset.mem_filter.mp hb).2
          have := b.isLt; omega
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2
          have h2 := (Finset.mem_filter.mp hb₂).2
          exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨⟨(a : ℕ) + 1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ?_⟩, ?_⟩
          · exact Fin.lt_def.mpr (by change (a : ℕ) < (a : ℕ) + 1 + k; omega)
          · change (a : ℕ) + 1 + k - ((a : ℕ) + 1) = k; omega
      rw [hcard]; congr 1
      have haN : (a : ℕ) ≤ N - 1 := by have := a.isLt; omega
      rw [Nat.cast_sub haN, Nat.cast_sub hN, Nat.cast_one]
    have hs2 : (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), (w b : ℝ)) =
        ∑ b : Fin N, ((b : ℝ) * (w b : ℝ)) := by
      have hcomm : (∑ a : Fin N, ∑ b : Fin N,
          if a < b then (w b : ℝ) else 0) =
          ∑ b : Fin N, ∑ a : Fin N, if a < b then (w b : ℝ) else 0 := Finset.sum_comm
      simp_rw [← Finset.sum_filter] at hcomm
      rw [hcomm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcard : (Finset.univ.filter (fun a : Fin N ↦ a < b)).card = (b : ℕ) := by
        rw [← Finset.card_range (b : ℕ)]
        refine Finset.card_bij (fun a _ ↦ (a : ℕ)) ?_ ?_ ?_
        · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        · intro _ _ _ _ heq; exact Fin.ext heq
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk b.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hge_real : 2 * ((N : ℝ) + 1) ≤ (∑ a : Fin N, (w a : ℝ) ^ 2) +
      ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) := by
    let m : ℕ := (Finset.univ.filter fun a : Fin N ↦ 1 ≤ w a).card
    have hm_le : m ≤ N := by
      simpa [m] using Finset.card_le_univ (Finset.univ.filter fun a : Fin N ↦ 1 ≤ w a)
    have hm_pos : 1 ≤ m := by
      refine Finset.card_pos.mpr ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hm_iff : ∀ a : Fin N, 1 ≤ w a ↔ (a : ℕ) < m :=
      filter_ge_one_iff_lt_card w hw_anti
    let r : Fin m → ℕ := fun a ↦ w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ - 1
    have hr_anti : ∀ a b : Fin m, a < b → r b ≤ r a := fun a b hab ↦
      Nat.sub_le_sub_right (hw_anti _ _ (Fin.lt_def.mpr hab)) 1
    have hw_eq_r : ∀ a : Fin m, w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ = r a + 1 := fun a ↦ by
      have h1 : 1 ≤ w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ := (hm_iff _).mpr a.isLt
      dsimp [r]; omega
    have hw_zero : ∀ a : Fin N, m ≤ (a : ℕ) → w a = 0 := fun a ha ↦ by
      have hnot := (hm_iff a).not.mpr (by omega)
      omega
    let R : ℕ := N + 1 - m
    have hR_sum : ∑ a : Fin m, r a = R := by
      have hsplit_sum : ∑ a : Fin N, (w a : ℝ) =
          ∑ a : Fin m, (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ (a : ℕ) < m)]
        have hzero_tail : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬(a : ℕ) < m),
            (w a : ℝ) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            have := hw_zero a (by have := (Finset.mem_filter.mp ha).2; omega)
            simp [this]
        rw [hzero_tail, add_zero, sum_head_fin hm_le]
      have hsum_r1 : ∑ a : Fin m, (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) =
          (∑ a : Fin m, (r a : ℝ)) + (m : ℝ) := by
        have hterm : ∀ a : Fin m, (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) =
            (r a : ℝ) + 1 := fun a ↦ by exact_mod_cast hw_eq_r a
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hw_r : ∑ a : Fin N, (w a : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hw_sum
      have hRr : (∑ a : Fin m, (r a : ℝ)) = ((N + 1 - m : ℕ) : ℝ) := by
        have hm1 : m ≤ N + 1 := by omega
        rw [Nat.cast_sub hm1]; push_cast; linarith
      exact_mod_cast hRr
    have hpeel_nat : ∑ a : Fin m, (2 * (a : ℕ) + 1) * r a ≤ R ^ 2 :=
      antitone_peel_sq_bound m R r hr_anti hR_sum
    have hsq_r_ge_1 : 1 ≤ ∑ a : Fin m, (r a) ^ 2 := by
      have hr0 : 1 ≤ r ⟨0, hm_pos⟩ := by
        have h0 := hw_eq_r ⟨0, hm_pos⟩
        have h0' : w ⟨0, lt_of_lt_of_le hm_pos hm_le⟩ = w ⟨0, hN⟩ := rfl
        dsimp [r]; omega
      have hterm : 1 ≤ (r ⟨0, hm_pos⟩) ^ 2 := by nlinarith
      exact le_trans hterm (Finset.single_le_sum (f := fun a : Fin m ↦ (r a) ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m)))
    have hsum_sq_eq : ∑ a : Fin N, ((w a : ℝ) ^ 2 - (w a : ℝ)) =
        (∑ a : Fin m, (r a : ℝ) ^ 2) + (R : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ (a : ℕ) < m)]
      have htail : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬(a : ℕ) < m),
          ((w a : ℝ) ^ 2 - (w a : ℝ)) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have := hw_zero a (by have := (Finset.mem_filter.mp ha).2; omega)
          simp [this]
      rw [htail, add_zero, sum_head_fin hm_le]
      have hterm_eq : ∀ a : Fin m,
          (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) ^ 2 -
            (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) =
          (r a : ℝ) ^ 2 + (r a : ℝ) := fun a ↦ by
        have := congr_arg (Nat.cast (R := ℝ)) (hw_eq_r a)
        push_cast at this; rw [this]; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      congr 1; exact_mod_cast hR_sum
    have hsum_aw_eq : 2 * ∑ a : Fin N, (a : ℝ) * (w a : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) + 2 * ∑ a : Fin m, (a : ℝ) * (r a : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ (a : ℕ) < m)]
      have htail : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬(a : ℕ) < m),
          (a : ℝ) * (w a : ℝ) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have := hw_zero a (by have := (Finset.mem_filter.mp ha).2; omega)
          simp [this]
      rw [htail, add_zero, sum_head_fin hm_le]
      have hlin_m : 2 * ∑ a : Fin m, (a : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hnat_fn : ∀ k : ℕ, 2 * ∑ a : Fin k, (a : ℕ) = k * (k - 1) := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [mul_add, ihk]
            cases k with
            | zero => simp
            | succ k => simp; ring
        have hnat_r : (2 : ℝ) * ∑ a : Fin m, (a : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat_fn m
        rw [hnat_r, Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_one]
      have hterm_eq : ∀ a : Fin m,
          ((⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : Fin N) : ℝ) *
            (w ⟨(a : ℕ), lt_of_lt_of_le a.isLt hm_le⟩ : ℝ) =
          (a : ℝ) * (r a : ℝ) + (a : ℝ) := fun a ↦ by
        have := congr_arg (Nat.cast (R := ℝ)) (hw_eq_r a)
        push_cast at this; rw [this]; simp; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, mul_add, hlin_m]
      ring
    have hpeel_real : 2 * ∑ a : Fin m, (a : ℝ) * (r a : ℝ) ≤ (R : ℝ) ^ 2 - (R : ℝ) := by
      have hpeel_r : ∑ a : Fin m, (2 * (a : ℝ) + 1) * (r a : ℝ) ≤ (R : ℝ) ^ 2 := by
        exact_mod_cast hpeel_nat
      have hsplit_r : ∑ a : Fin m, (2 * (a : ℝ) + 1) * (r a : ℝ) =
          2 * ∑ a : Fin m, (a : ℝ) * (r a : ℝ) + ∑ a : Fin m, (r a : ℝ) := by
        have hterm : ∀ a : Fin m, (2 * (a : ℝ) + 1) * (r a : ℝ) =
            2 * ((a : ℝ) * (r a : ℝ)) + (r a : ℝ) := fun a ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hRr : ∑ a : Fin m, (r a : ℝ) = (R : ℝ) := by exact_mod_cast hR_sum
      linarith
    have hw_r : ∑ a : Fin N, (w a : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hw_sum
    have hR_real : (R : ℝ) = (N : ℝ) + 1 - (m : ℝ) := by
      have hle : m ≤ N + 1 := by omega
      dsimp [R]; rw [Nat.cast_sub hle]; push_cast; ring
    have hm_le_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
    have hm_pos_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hsq_r_real : (1 : ℝ) ≤ ∑ a : Fin m, (r a : ℝ) ^ 2 := by exact_mod_cast hsq_r_ge_1
    have hw_expand : (∑ a : Fin N, (w a : ℝ) ^ 2) +
        ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) - 2 * ((N : ℝ) + 1) =
        ∑ a : Fin N, ((w a : ℝ) ^ 2 - (w a : ℝ)) +
          ((N : ℝ) * ((N : ℝ) + 1) - 2 * ((N : ℝ) + 1) -
            2 * ∑ a : Fin N, (a : ℝ) * (w a : ℝ)) := by
      have hterm : ∀ a : Fin N, ((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ) =
          -(w a : ℝ) + (N : ℝ) * (w a : ℝ) - 2 * ((a : ℝ) * (w a : ℝ)) := fun a ↦ by ring
      have hsum1 : ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) =
          -(∑ a : Fin N, (w a : ℝ)) + (N : ℝ) * ∑ a : Fin N, (w a : ℝ) -
            2 * ∑ a : Fin N, (a : ℝ) * (w a : ℝ) := by
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
      have hsum2 : ∑ a : Fin N, ((w a : ℝ) ^ 2 - (w a : ℝ)) =
          (∑ a : Fin N, (w a : ℝ) ^ 2) - ∑ a : Fin N, (w a : ℝ) := by
        rw [Finset.sum_sub_distrib]
      rw [hsum1, hsum2, hw_r]; ring
    have hfinal : (0 : ℝ) ≤ (∑ a : Fin N, (w a : ℝ) ^ 2) +
        ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) - 2 * ((N : ℝ) + 1) := by
      have hnonneg_prod : (0 : ℝ) ≤ ((N : ℝ) - (m : ℝ)) * (2 * (m : ℝ) - 1) :=
        mul_nonneg (sub_nonneg.mpr hm_le_r) (by linarith)
      have hlower :
          ((N : ℝ) - (m : ℝ)) * (2 * (m : ℝ) - 1) - 1 + ∑ a : Fin m, (r a : ℝ) ^ 2 ≤
            (∑ a : Fin N, (w a : ℝ) ^ 2) +
              ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ)) - 2 * ((N : ℝ) + 1) := by
        rw [hw_expand, hsum_sq_eq, hsum_aw_eq]
        nlinarith [hR_real, hpeel_real]
      linarith
    linarith
  rw [hpair_eq]
  have hgoal_eq : (1 / 2 : ℝ) * ((∑ a : Fin N, (w a : ℝ) ^ 2) +
      ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ))) -
      ((N : ℝ) + 1) ^ 2 / (2 * (N : ℝ)) -
      ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)) =
      (1 / 2 : ℝ) * (((∑ a : Fin N, (w a : ℝ) ^ 2) +
        ∑ a : Fin N, (((N : ℝ) - 1 - 2 * (a : ℝ)) * (w a : ℝ))) - 2 * ((N : ℝ) + 1)) := by
    field_simp; ring
  linarith

private lemma weightProj_blockFlavorOp_mem [Fintype V] [LinearOrder V] (B : Finset V)
    (a b : Fin N) (hab : a ≠ b) (w : Fin N → ℕ) {φ : FockSpace V N}
    (hφ : φ ∈ fullBlockSubspace V N B) :
    weightProj B (fun c ↦ if c = a then w a + 1 else if c = b then w b - 1 else w c)
      (blockFlavorOp B a b (weightProj B w φ)) =
      blockFlavorOp B a b (weightProj B w φ) := by
  have hmem := blockFlavorOp_weightProj_mem B a b hab w hφ
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add, ha, hb])
    (fun r _ _ ha ↦ by rw [map_smul, ha]) hmem
  rintro _ ⟨S, _, _, hSw, rfl⟩
  rw [weightProj_fockBasis, ite_eq_left hSw]

private lemma weightProj_fullBlockSubspace_eigenspace_ne_zero [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N) (B : Finset V) {ψ : FockSpace V N}
    (hψ : ψ ∈ fullBlockSubspace V N B) (hne : ψ ≠ 0) {μ : ℝ}
    (hμ : blockCasimirOp gen B ψ = μ • ψ) :
    ∃ (φ : FockSpace V N) (w : Fin N → ℕ),
      φ ∈ fullBlockSubspace V N B ∧ φ ≠ 0 ∧ blockCasimirOp gen B φ = μ • φ ∧
      weightProj B w φ = φ ∧ (∀ a b : Fin N, a < b → blockFlavorOp B a b φ = 0) ∧
      (∀ a b : Fin N, a < b → w b ≤ w a) ∧ ∑ a : Fin N, w a = N + 1 := by
  classical
  let P : Set ℕ := {k : ℕ | ∃ (φ : FockSpace V N) (w : Fin N → ℕ),
    φ ∈ fullBlockSubspace V N B ∧ φ ≠ 0 ∧ blockCasimirOp gen B φ = μ • φ ∧
    weightProj B w φ = φ ∧ ∑ a : Fin N, w a = N + 1 ∧
    (∑ a : Fin N, (N - (a : ℕ)) * w a) = k}
  have hP_le : ∀ k ∈ P, k ≤ N * (N + 1) := by
    rintro k ⟨_, w, _, _, _, _, hw_sum, rfl⟩
    calc ∑ a : Fin N, (N - (a : ℕ)) * w a
        ≤ ∑ a : Fin N, N * w a :=
          Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le N _)
      _ = N * ∑ a : Fin N, w a := (Finset.mul_sum _ _ _).symm
      _ = N * (N + 1) := by rw [hw_sum]
  obtain ⟨w0, hw0_sum, hw0_ne⟩ := exists_nonzero_weightProj B hψ hne
  have hP_ne : P.Nonempty := by
    refine ⟨∑ a : Fin N, (N - (a : ℕ)) * w0 a, weightProj B w0 ψ, w0,
      weightProj_mem_fullBlockSubspace B w0 hψ, hw0_ne, ?_, ?_, hw0_sum, rfl⟩
    · rw [← weightProj_comm_blockCasimirOp gen hN B w0 hψ, hμ, map_smul]
    · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
          rw [map_add, map_add, ha, hb])
        (fun r _ _ ha ↦ by rw [map_smul, map_smul, ha]) hψ
      rintro _ ⟨S, _, _, rfl⟩
      rw [weightProj_fockBasis]
      split_ifs with hSw
      · rw [weightProj_fockBasis, ite_eq_left hSw]
      · simp
  have hk_ex : ∃ k_max ∈ P, ∀ k ∈ P, k ≤ k_max := by
    let S_fin : Finset ℕ := (Finset.range (N * (N + 1) + 1)).filter (· ∈ P)
    have hS_ne : S_fin.Nonempty := by
      obtain ⟨k0, hk0⟩ := hP_ne
      exact ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_le k0 hk0; omega), hk0⟩⟩
    obtain ⟨k_max, hk_mem, hk_max⟩ := Finset.exists_max_image S_fin id hS_ne
    refine ⟨k_max, (Finset.mem_filter.mp hk_mem).2, fun k hk ↦ ?_⟩
    exact hk_max k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_le k hk; omega), hk⟩)
  obtain ⟨k_max, hk_mem, hk_max⟩ := hk_ex
  obtain ⟨φ, w, hφ_mem, hφ_ne, hφ_eig, hφ_wt, hw_sum, hscore⟩ := hk_mem
  have hraise_zero : ∀ a b : Fin N, a < b → blockFlavorOp B a b φ = 0 := by
    intro a b hab
    by_contra hne_ab
    have hw_b_pos : 1 ≤ w b := by
      by_contra hb0
      have hb_zero : w b = 0 := by omega
      have hvanish : blockFlavorOp B a b φ = 0 := by
        rw [← hφ_wt]
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
            rw [map_add, map_add, ha, hb, add_zero])
          (fun r _ _ ha ↦ by rw [map_smul, map_smul, ha, smul_zero]) hφ_mem
        rintro _ ⟨S, hS, _, rfl⟩
        rw [weightProj_fockBasis]
        split_ifs with hSw
        · rw [blockFlavorOp_def]
          rw [LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [LinearMap.comp_apply, createOp_annihilateOp_sameSite_fockBasis i a b hS]
          split_ifs with hSi
          · have hpos : 0 < blockWeight B S b :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hSi⟩⟩
            rw [hSw b, hb_zero] at hpos; omega
          · rfl
        · simp
      exact hne_ab hvanish
    let w' : Fin N → ℕ := fun c ↦
      if c = a then w a + 1 else if c = b then w b - 1 else w c
    have hmem_new : blockFlavorOp B a b φ ∈ fullBlockSubspace V N B :=
      blockFlavorOp_mem_fullBlockSubspace B a b hφ_mem
    have heig_new : blockCasimirOp gen B (blockFlavorOp B a b φ) =
        μ • blockFlavorOp B a b φ := by
      rw [blockCasimirOp_comm_blockFlavorOp gen hN, hφ_eig, map_smul]
    have hwt_new : weightProj B w' (blockFlavorOp B a b φ) = blockFlavorOp B a b φ := by
      rw [← hφ_wt]; exact weightProj_blockFlavorOp_mem B a b (ne_of_lt hab) w hφ_mem
    have hw'_sum : ∑ c : Fin N, w' c = N + 1 := by
      have hne_ba : b ≠ a := ne_of_gt hab
      have hs : ∑ c : Fin N, w' c + 1 = ∑ c : Fin N, w c + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) _
            (Finset.mem_erase.mpr ⟨hne_ba, Finset.mem_univ b⟩)]
        have h1 : w' a = w a + 1 := by simp [w']
        have h2 : w' b = w b - 1 := by simp [w', hne_ba]
        have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, w' c =
            ∑ c ∈ (Finset.univ.erase a).erase b, w c :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hcb := (Finset.mem_erase.mp hc).1
            have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            simp [w', hca, hcb]
        rw [← Finset.add_sum_erase (s := Finset.univ) (f := w) (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) w
            (Finset.mem_erase.mpr ⟨hne_ba, Finset.mem_univ b⟩), h1, h2, hrest]
        omega
      omega
    have hscore_gt : k_max < ∑ c : Fin N, (N - (c : ℕ)) * w' c := by
      have hne_ba : b ≠ a := ne_of_gt hab
      have ha_lt_N : (a : ℕ) < N := a.isLt
      have hb_lt_N : (b : ℕ) < N := b.isLt
      have hlt_ab : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
      rw [← hscore,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hne_ba, Finset.mem_univ b⟩),
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun c : Fin N ↦ (N - (c : ℕ)) * w' c)
          (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) (fun c : Fin N ↦ (N - (c : ℕ)) * w' c)
          (Finset.mem_erase.mpr ⟨hne_ba, Finset.mem_univ b⟩)]
      have h1 : (N - (a : ℕ)) * w' a = (N - (a : ℕ)) * (w a + 1) := by simp [w']
      have h2 : (N - (b : ℕ)) * w' b = (N - (b : ℕ)) * (w b - 1) := by simp [w', hne_ba]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, (N - (c : ℕ)) * w' c =
          ∑ c ∈ (Finset.univ.erase a).erase b, (N - (c : ℕ)) * w c :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hcb := (Finset.mem_erase.mp hc).1
          have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [w', hca, hcb]
      rw [h1, h2, hrest]
      nlinarith [Nat.sub_add_cancel (le_of_lt hb_lt_N), Nat.sub_add_cancel (le_of_lt ha_lt_N),
        Nat.sub_add_cancel hw_b_pos]
    have hle_max := hk_max _ ⟨blockFlavorOp B a b φ, w', hmem_new, hne_ab, heig_new, hwt_new,
      hw'_sum, rfl⟩
    omega
  have hw_anti : ∀ a b : Fin N, a < b → w b ≤ w a := by
    intro a b hab
    have hcomm := blockFlavorOp_comm B a b b a φ
    simp only [↓reduceIte] at hcomm
    have hba_zero : blockFlavorOp B a b (blockFlavorOp B b a φ) -
        blockFlavorOp B b a (blockFlavorOp B a b φ) =
        blockFlavorOp B a a φ - blockFlavorOp B b b φ := by
      simpa [hab.ne.symm] using hcomm
    have hdiag : ∀ c : Fin N, blockFlavorOp B c c φ = (w c : ℝ) • φ := fun c ↦ by
      rw [← hφ_wt]; exact blockFlavorOp_diag_weightProj B w c hφ_mem
    rw [hraise_zero a b hab, map_zero, sub_zero, hdiag a, hdiag b] at hba_zero
    have hinner_eq := congr_arg (fun u ↦ fockInner φ u) hba_zero
    rw [← fockInner_blockFlavorOp B b a φ (blockFlavorOp B b a φ), sub_eq_add_neg,
      ← neg_one_smul ℝ ((w b : ℝ) • φ), fockInner_add_right, fockInner_smul_right,
      fockInner_smul_right, fockInner_smul_right] at hinner_eq
    have hpos : 0 < fockInner φ φ :=
      lt_of_le_of_ne (fockInner_self_nonneg φ) (Ne.symm fun h ↦
        hφ_ne ((fockInner_self_eq_zero φ).mp h))
    have hnn := fockInner_self_nonneg (blockFlavorOp B b a φ)
    have hle_real : (w b : ℝ) ≤ (w a : ℝ) := by nlinarith
    exact_mod_cast hle_real
  exact ⟨φ, w, hφ_mem, hφ_ne, hφ_eig, hφ_wt, hraise_zero, hw_anti, hw_sum⟩

private lemma highestWeight_casimir_ge [Fintype V] [LinearOrder V] (gen : SUNGenerators N)
    (hN : 1 ≤ N) (B : Finset V) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B)
    (hne : ψ ≠ 0) {μ : ℝ} (hμ : blockCasimirOp gen B ψ = μ • ψ) :
    ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)) ≤ μ := by
  obtain ⟨φ, w, hφ_mem, hφ_ne, hφ_eig, hφ_wt, hraise_zero, hw_anti, hw_sum⟩ :=
    weightProj_fullBlockSubspace_eigenspace_ne_zero gen hN B hψ hne hμ
  have hdiag : ∀ c : Fin N, blockFlavorOp B c c φ = (w c : ℝ) • φ := fun c ↦ by
    rw [← hφ_wt]; exact blockFlavorOp_diag_weightProj B w c hφ_mem
  have hlower_pair : ∀ a b : Fin N, a < b →
      fockInner φ (blockFlavorOp B b a (blockFlavorOp B a b φ)) = 0 ∧
      fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) =
        ((w a : ℝ) - (w b : ℝ)) * fockInner φ φ := by
    intro a b hab
    refine ⟨by rw [hraise_zero a b hab, map_zero, fockInner_zero_right], ?_⟩
    have hcomm := blockFlavorOp_comm B a b b a φ
    simp only [↓reduceIte] at hcomm
    have hce : blockFlavorOp B a b (blockFlavorOp B b a φ) =
        blockFlavorOp B a a φ - blockFlavorOp B b b φ := by
      have h1 : blockFlavorOp B a b (blockFlavorOp B b a φ) -
          blockFlavorOp B b a (blockFlavorOp B a b φ) =
          blockFlavorOp B a a φ - blockFlavorOp B b b φ := by
        simpa [hab.ne.symm] using hcomm
      rw [hraise_zero a b hab, map_zero, sub_zero] at h1
      exact h1
    rw [hce, hdiag a, hdiag b, sub_eq_add_neg, ← neg_one_smul ℝ ((w b : ℝ) • φ),
      fockInner_add_right, fockInner_smul_right, fockInner_smul_right, fockInner_smul_right]
    ring
  have hsplit_pairs : ∑ a : Fin N, ∑ b : Fin N,
      fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) =
      (∑ a : Fin N, (w a : ℝ) ^ 2 +
        ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          ((w a : ℝ) - (w b : ℝ))) * fockInner φ φ := by
    have htri : ∀ a : Fin N,
        (∑ b : Fin N, fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ))) =
        fockInner φ (blockFlavorOp B a a (blockFlavorOp B a a φ)) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ b < a),
          fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) := fun a ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_assoc]
      congr 1
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a)
        (fun b : Fin N ↦ a < b) (fun b ↦ fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)))
      rw [← hpart]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨hne, hna⟩ ↦ lt_of_le_of_ne (not_lt.mp hna) hne,
          fun hlt ↦ ⟨hlt.ne, not_lt.mpr hlt.le⟩⟩
    simp_rw [htri, Finset.sum_add_distrib]
    have hsdiag : ∑ a : Fin N, fockInner φ (blockFlavorOp B a a (blockFlavorOp B a a φ)) =
        (∑ a : Fin N, (w a : ℝ) ^ 2) * fockInner φ φ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hdiag a, map_smul, hdiag a, smul_smul, fockInner_smul_right]; ring
    have hsup : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
        fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) =
        (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          ((w a : ℝ) - (w b : ℝ))) * fockInner φ φ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact (hlower_pair a b (Finset.mem_filter.mp hb).2).2
    have hslo : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ b < a),
        fockInner φ (blockFlavorOp B a b (blockFlavorOp B b a φ)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      exact (hlower_pair b a (Finset.mem_filter.mp hb).2).1
    rw [hsdiag, hsup, hslo, add_zero, add_mul]
  have htot : fockInner φ ((∑ a : Fin N, blockFlavorOp B a a)
      ((∑ a : Fin N, blockFlavorOp B a a) φ)) =
      ((N : ℝ) + 1) ^ 2 * fockInner φ φ := by
    have h1 : (∑ a : Fin N, blockFlavorOp B a a) φ = ((N : ℝ) + 1) • φ := by
      rw [LinearMap.sum_apply]
      simp_rw [hdiag]
      rw [← Finset.sum_smul]
      congr 1; exact_mod_cast hw_sum
    rw [h1, map_smul, h1, smul_smul, fockInner_smul_right]; ring
  have hcas : fockInner φ (blockCasimirOp gen B φ) =
      ((1 / 2 : ℝ) * (∑ a : Fin N, (w a : ℝ) ^ 2 +
        ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          ((w a : ℝ) - (w b : ℝ))) -
        ((N : ℝ) + 1) ^ 2 / (2 * (N : ℝ))) * fockInner φ φ := by
    rw [blockCasimirOp_eq_blockFlavorOp gen hN B φ, sub_eq_add_neg,
      ← neg_one_smul ℝ ((1 / (2 * (N : ℝ))) • _), fockInner_add_right, fockInner_smul_right,
      fockInner_smul_right, fockInner_smul_right, fockInner_sum_right]
    simp_rw [fockInner_sum_right]
    rw [hsplit_pairs, htot]
    ring
  have hpos : 0 < fockInner φ φ :=
    lt_of_le_of_ne (fockInner_self_nonneg φ) (Ne.symm fun h ↦
      hφ_ne ((fockInner_self_eq_zero φ).mp h))
  have hlhs : fockInner φ (blockCasimirOp gen B φ) = μ * fockInner φ φ := by
    rw [hφ_eig, fockInner_smul_right]
  have hineq := partition_casimir_ineq N hN w hw_anti hw_sum
  have hmul : (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner φ φ ≤ μ * fockInner φ φ := by
    rw [← hlhs, hcas]
    exact mul_le_mul_of_nonneg_right hineq (le_of_lt hpos)
  exact le_of_mul_le_mul_right hmul hpos

/-- **Appendix C Casimir lower bound for `N + 1` fermions in `B` (Eq. (19), lines 520–522)**:
for `1 ≤ N` and any state `ψ` in the span of single-occupancy basis states with `N + 1` occupied
sites in `B`,
`((N^2 - 1) / (2N)) ⟨ψ | ψ⟩ ≤ ⟨ψ | (∑_{i ∈ B} λ_i)^2 ψ⟩`,
with equality if and only if `IsBlockFlavorSinglet` / `IsBlockFundRep gen B ψ`. -/
theorem blockCasimirOp_lower_bound_of_card_eq_succ [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N)
    (B : Finset V) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) :
    (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ ≤
      fockInner ψ (blockCasimirOp gen B ψ) ∧
    (fockInner ψ (blockCasimirOp gen B ψ) = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ ↔
      IsBlockFundRep gen B ψ) := by
  classical
  let ι := {S : Finset (V ×ₗ Fin N) // IsSingleOccupancy S ∧
    (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N + 1}
  let M : Matrix ι ι ℝ := fun S T ↦ fockInner (fockBasis S.1) (blockCasimirOp gen B (fockBasis T.1))
  have hM : M.IsHermitian := by
    ext S T
    change M T S = M S T
    dsimp only [M]
    rw [fockInner_symm, fockInner_blockCasimirOp_symm]
  let c0 : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
  have hdecomp : ∀ x ∈ fullBlockSubspace V N B,
      x = ∑ S : ι, (fockBasis.repr x S.1) • fockBasis S.1 := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
        rw [← hu, ← hv])
      (fun r u _ hu ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rw [← hu]) hx
    rintro _ ⟨S, hS, hcard, rfl⟩
    let s : ι := ⟨S, hS, hcard⟩
    symm
    rw [Finset.sum_eq_single s]
    · simp [s]
    · intro t _ hts
      have hne : t.1 ≠ S := fun h ↦ hts (Subtype.ext h)
      simp [Module.Basis.repr_self, hne.symm]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hinner_coord : ∀ x y : FockSpace V N,
      x ∈ fullBlockSubspace V N B → y ∈ fullBlockSubspace V N B →
      fockInner x y = ∑ S : ι, fockBasis.repr x S.1 * fockBasis.repr y S.1 := by
    intro x y hx hy
    conv_lhs => rw [hdecomp x hx, hdecomp y hy]
    rw [fockInner_sum_left]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [fockInner_smul_left, fockInner_sum_right]
    refine congr_arg _ ?_
    rw [Finset.sum_eq_single S]
    · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
    · intro T _ hTS
      have hne : S.1 ≠ T.1 := fun h ↦ hTS (Subtype.ext h).symm
      rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right hne, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ S) hs
  have hcas_coord : ∀ x : FockSpace V N, x ∈ fullBlockSubspace V N B → ∀ S : ι,
      fockBasis.repr (blockCasimirOp gen B x) S.1 =
        ∑ T : ι, M S T * fockBasis.repr x T.1 := by
    intro x hx S
    have hcoeff : ∀ y : FockSpace V N, fockInner (fockBasis S.1) y = fockBasis.repr y S.1 := by
      intro y
      conv_lhs => rw [← fockBasis.sum_repr y]
      rw [fockInner_sum_right, Finset.sum_eq_single S.1]
      · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
      · intro T _ hTS
        rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right hTS.symm, mul_zero]
      · intro hs; exact absurd (Finset.mem_univ S.1) hs
    rw [← hcoeff]
    conv_lhs => rw [hdecomp x hx]
    rw [map_sum, fockInner_sum_right]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_smul, fockInner_smul_right]
    dsimp [M]; ring
  have heig_ge : ∀ j : ι, c0 ≤ hM.eigenvalues j := by
    intro j
    let vj : FockSpace V N := ∑ S : ι, (hM.eigenvectorBasis j S) • fockBasis S.1
    have hvj_mem : vj ∈ fullBlockSubspace V N B :=
      Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨S.1, S.2.1, S.2.2, rfl⟩)
    have hvj_ne : vj ≠ 0 := by
      intro hz
      have hnorm := hM.eigenvectorBasis.orthonormal.1 j
      have hc : ∀ S : ι, (hM.eigenvectorBasis j S) = 0 := fun S ↦ by
        have hrepr := congr_arg (fun u ↦ fockInner (fockBasis S.1) u) hz
        rw [fockInner_zero_right, fockInner_sum_right] at hrepr
        have hterm : ∑ T : ι,
            fockInner (fockBasis S.1) ((hM.eigenvectorBasis j T) • fockBasis T.1) =
            hM.eigenvectorBasis j S := by
          rw [Finset.sum_eq_single S]
          · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
          · intro T _ hTS
            rw [fockInner_smul_right, fockInner_fockBasis,
              ite_eq_right (fun h ↦ hTS (Subtype.ext h).symm), mul_zero]
          · intro hs; exact absurd (Finset.mem_univ S) hs
        rwa [hterm] at hrepr
      have h0 : hM.eigenvectorBasis j = 0 := PiLp.ext fun S ↦ hc S
      rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hvj_eig : blockCasimirOp gen B vj = (hM.eigenvalues j) • vj := by
      have hmem := blockCasimirOp_mem_fullBlockSubspace gen hN B hvj_mem
      rw [hdecomp (blockCasimirOp gen B vj) hmem]
      dsimp only [vj]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [smul_smul, hcas_coord vj hvj_mem S]
      have hrepr_vj : ∀ T : ι, fockBasis.repr vj T.1 = hM.eigenvectorBasis j T := fun T ↦ by
        have hc : fockInner (fockBasis T.1) vj = fockBasis.repr vj T.1 := by
          conv_lhs => rw [← fockBasis.sum_repr vj]
          rw [fockInner_sum_right, Finset.sum_eq_single T.1]
          · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
          · intro U _ hUT
            rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right hUT.symm, mul_zero]
          · intro ht; exact absurd (Finset.mem_univ T.1) ht
        rw [← hc]; dsimp [vj]; rw [fockInner_sum_right, Finset.sum_eq_single T]
        · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
        · intro U _ hUT
          rw [fockInner_smul_right, fockInner_fockBasis,
            ite_eq_right (fun h ↦ hUT (Subtype.ext h).symm), mul_zero]
        · intro ht; exact absurd (Finset.mem_univ T) ht
      simp_rw [hrepr_vj]
      congr 1
      have hmv := congr_fun (hM.mulVec_eigenvectorBasis j) S
      simpa [Matrix.mulVec, dotProduct] using hmv
    exact highestWeight_casimir_ge gen hN B hvj_mem hvj_ne hvj_eig
  let xvec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun S : ι ↦ fockBasis.repr ψ S.1)
  let b := hM.eigenvectorBasis
  let coeff : ι → ℝ := fun j ↦ @inner ℝ (EuclideanSpace ℝ ι) _ (b j) xvec
  have hx_inner : fockInner ψ ψ = ∑ j : ι, coeff j ^ 2 := by
    rw [hinner_coord ψ ψ hψ hψ]
    have hnorm : ‖xvec‖ ^ 2 = ∑ j : ι, coeff j ^ 2 := by
      have h1 := b.sum_sq_norm_inner_right xvec
      simp only [Real.norm_eq_abs, sq_abs] at h1
      exact h1.symm
    have hxn : ‖xvec‖ ^ 2 = ∑ S : ι, fockBasis.repr ψ S.1 * fockBasis.repr ψ S.1 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp [xvec, sq]
    linarith
  have hMv_b : ∀ j : ι, Matrix.toEuclideanLin M (b j) = hM.eigenvalues j • b j := fun j ↦ by
    apply PiLp.ext; intro S
    rw [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
    exact congr_fun (hM.mulVec_eigenvectorBasis j) S
  have hcas_quad : fockInner ψ (blockCasimirOp gen B ψ) =
      ∑ j : ι, hM.eigenvalues j * coeff j ^ 2 := by
    have hmem := blockCasimirOp_mem_fullBlockSubspace gen hN B hψ
    rw [hinner_coord ψ (blockCasimirOp gen B ψ) hψ hmem]
    simp_rw [hcas_coord ψ hψ]
    have hquad_mat : (∑ S : ι, fockBasis.repr ψ S.1 * ∑ T : ι, M S T * fockBasis.repr ψ T.1) =
        @inner ℝ (EuclideanSpace ℝ ι) _ xvec (Matrix.toEuclideanLin M xvec) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      change fockBasis.repr ψ S.1 * (∑ T : ι, M S T * fockBasis.repr ψ T.1) =
        (∑ T : ι, M S T * fockBasis.repr ψ T.1) * fockBasis.repr ψ S.1
      rw [mul_comm]
    rw [hquad_mat]
    have hrep : ∑ j : ι, coeff j • b j = xvec := b.sum_repr' xvec
    have hlin : Matrix.toEuclideanLin M xvec =
        ∑ j : ι, (coeff j * hM.eigenvalues j) • b j := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hMv_b j, smul_smul]
    rw [hlin, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm]
    dsimp [coeff]; ring
  have hge : c0 * fockInner ψ ψ ≤ fockInner ψ (blockCasimirOp gen B ψ) := by
    rw [hx_inner, hcas_quad, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (heig_ge j) (sq_nonneg _)
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hfund ↦ ?_⟩⟩
  · have hzero_sum : ∑ j : ι, (hM.eigenvalues j - c0) * coeff j ^ 2 = 0 := by
      have heq1 : fockInner ψ (blockCasimirOp gen B ψ) - c0 * fockInner ψ ψ = 0 :=
        sub_eq_zero.mpr heq
      rw [hcas_quad, hx_inner, Finset.mul_sum, ← Finset.sum_sub_distrib] at heq1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans heq1
      ring
    have hterm_zero : ∀ j : ι, (hM.eigenvalues j - c0) * coeff j ^ 2 = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (heig_ge k)) (sq_nonneg _)).mp hzero_sum j (Finset.mem_univ j)
    have heig_j : ∀ j : ι, coeff j = 0 ∨ hM.eigenvalues j = c0 := fun j ↦ by
      rcases mul_eq_zero.mp (hterm_zero j) with h | h
      · exact Or.inr (sub_eq_zero.mp h)
      · exact Or.inl (sq_eq_zero_iff.mp h)
    have hrep : ∑ j : ι, coeff j • b j = xvec := b.sum_repr' xvec
    have hMv : Matrix.toEuclideanLin M xvec = c0 • xvec := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      conv_rhs => rw [← hrep]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases heig_j j with hc0 | hej
      · have hc0' : coeff j = 0 := hc0
        rw [hc0', zero_smul, map_zero, smul_zero]
      · rw [map_smul, hMv_b j, hej, smul_comm]
    rw [isBlockFundRep_iff]
    have hmem := blockCasimirOp_mem_fullBlockSubspace gen hN B hψ
    conv_lhs => rw [hdecomp (blockCasimirOp gen B ψ) hmem]
    conv_rhs => rw [hdecomp ψ hψ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_smul, hcas_coord ψ hψ S]
    have hS : (Matrix.toEuclideanLin M xvec) S = (c0 • xvec) S :=
      congr_arg (fun v : EuclideanSpace ℝ ι ↦ v S) hMv
    rw [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at hS
    change (∑ T : ι, M S T * fockBasis.repr ψ T.1) = c0 * fockBasis.repr ψ S.1 at hS
    exact congr_arg (· • fockBasis S.1) hS
  · rw [hfund, fockInner_smul_right]

/-- **Appendix C Casimir difference lower bound for `N + 1` fermions in `B` (Eq. (19), line 522)**:
for `1 ≤ N` and any state `ψ ∈ fullBlockSubspace V N B`,
`-((N^2 - 1) / 2) ⟨ψ | ψ⟩ ≤ ⟨ψ | ((∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2) ψ⟩`,
with equality if and only if `IsBlockFundRep gen B ψ`. -/
theorem blockCasimirDiffOp_lower_bound_of_card_eq_succ [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N)
    (B : Finset V) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) :
    -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ ≤
      fockInner ψ (blockCasimirDiffOp gen B ψ) ∧
    (fockInner ψ (blockCasimirDiffOp gen B ψ) = -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ ↔
      IsBlockFundRep gen B ψ) := by
  have hsingle_eig : blockSingleCasimirSumOp gen B ψ =
      (((N : ℝ) + 1) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) • ψ := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add, smul_add, ha, hb])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) hψ
    rintro _ ⟨S, hS, hcard, rfl⟩
    rw [blockSingleCasimirSumOp_def]
    rw [LinearMap.sum_apply]
    have hterm : ∀ i : V, heisenbergDotOp gen i i (fockBasis S) =
        (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) •
          (if siteFlavorOpt S i ≠ none then fockBasis S else 0) := fun i ↦ by
      rw [heisenbergDotOp_self_fockBasis gen i hS]
      cases hSi : siteFlavorOpt S i with
      | none =>
        have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSi
        have hnum : siteNumOp i (fockBasis S) = 0 := by
          simp only [siteNumOp_apply, numOp_fockBasis]
          exact Finset.sum_eq_zero fun a _ ↦ by rw [ite_eq_right]; exact fun hm ↦ absurd hm (hno a)
        simp [hnum]
      | some a₀ =>
        have hm := mem_of_siteFlavorOpt_eq_some hSi
        have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hSi
        have hnum : siteNumOp i (fockBasis S) = fockBasis S := by
          simp only [siteNumOp_apply, numOp_fockBasis]
          rw [Finset.sum_eq_single a₀]
          · simp [hm]
          · intro a _ haa; rw [ite_eq_right]
            intro hm'; have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
              Finset.mem_filter.mpr ⟨hm', rfl⟩
            rw [hfi, Finset.mem_singleton] at hf
            exact haa (congr_arg (fun p ↦ (ofLex p).2) hf)
          · intro ha; exact absurd (Finset.mem_univ a₀) ha
        simp [hnum]
    simp_rw [hterm]
    rw [← Finset.smul_sum, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      hcard, smul_smul]
    push_cast; rw [mul_comm]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : fockInner ψ (blockCasimirDiffOp gen B ψ) =
      fockInner ψ (blockCasimirOp gen B ψ) -
        (((N : ℝ) + 1) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) * fockInner ψ ψ := by
    rw [blockCasimirDiffOp_def, LinearMap.sub_apply, hsingle_eig, sub_eq_add_neg,
      ← neg_one_smul ℝ (_ • ψ), fockInner_add_right, fockInner_smul_right, fockInner_smul_right]
    ring
  have halg : (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) -
      ((N : ℝ) + 1) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) =
      -(((N : ℝ) ^ 2 - 1) / 2) := by
    field_simp; ring
  have hbound := blockCasimirOp_lower_bound_of_card_eq_succ gen hN B hψ
  rw [hdiff]
  refine ⟨by linarith [hbound.1, show (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ -
    ((N : ℝ) + 1) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ =
    -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ by linear_combination fockInner ψ ψ * halg], ?_⟩
  rw [← hbound.2]
  constructor <;> intro h <;> linarith [show (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ -
    ((N : ℝ) + 1) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * fockInner ψ ψ =
    -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ by linear_combination fockInner ψ ψ * halg]

/-- **Appendix C Casimir eigenvalue lower bound for `N` or `N + 1` fermions in `B` (Eq. (19))**:
for `1 ≤ N` and any state `ψ` in the span of single-occupancy states having `N` or `N + 1` occupied
sites in `B` (`ψ = ψ_N + ψ_{N+1}`),
`-((N^2 - 1) / 2) ⟨ψ | ψ⟩ ≤ ⟨ψ | ((∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2) ψ⟩`,
with equality if and only if the `N`-fermion part is an `SU(N)` flavor-singlet and the
`(N + 1)`-fermion part lies in the fundamental representation on `B`. -/
theorem blockCasimirDiffOp_lower_bound [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N) (B : Finset V)
    {ψN ψSucc : FockSpace V N}
    (hψN : ψN ∈ Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
      IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N ∧
      v = fockBasis S})
    (hψSucc : ψSucc ∈ fullBlockSubspace V N B) :
    -(((N : ℝ) ^ 2 - 1) / 2) * fockInner (ψN + ψSucc) (ψN + ψSucc) ≤
      fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) ∧
    (fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) =
        -(((N : ℝ) ^ 2 - 1) / 2) * fockInner (ψN + ψSucc) (ψN + ψSucc) ↔
      IsBlockFlavorSinglet gen B ψN ∧ IsBlockFundRep gen B ψSucc) := by
  have horth_mem : ∀ k : ℕ, ∀ u ∈ Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
      IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = k ∧
      v = fockBasis S},
      ∀ {S : Finset (V ×ₗ Fin N)},
        (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card ≠ k →
        fockInner u (fockBasis S) = 0 := by
    intro k u hu S hcard
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [fockInner_add_left, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [fockInner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨T, _, hTcard, rfl⟩
    rw [fockInner_fockBasis, ite_eq_right]
    intro hTS; exact hcard (hTS ▸ hTcard)
  have horth : fockInner ψN ψSucc = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [fockInner_add_right, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [fockInner_smul_right, ha, mul_zero]) hψSucc
    rintro _ ⟨S, _, hS, rfl⟩
    exact horth_mem N ψN hψN (by omega)
  have hcas_mem_succ : blockCasimirDiffOp gen B ψSucc ∈ fullBlockSubspace V N B := by
    rw [blockCasimirDiffOp_def]
    refine Submodule.sub_mem _ (blockCasimirOp_mem_fullBlockSubspace gen hN B hψSucc) ?_
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hψSucc
    rintro _ ⟨S, hS, hcard, rfl⟩
    rw [blockSingleCasimirSumOp_def]
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [heisenbergDotOp_self_fockBasis gen i hS]
    refine Submodule.smul_mem _ _ ?_
    cases hSi : siteFlavorOpt S i with
    | none =>
      have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSi
      have hnum : siteNumOp i (fockBasis S) = 0 := by
        simp only [siteNumOp_apply, numOp_fockBasis]
        exact Finset.sum_eq_zero fun a _ ↦ by rw [ite_eq_right]; exact fun hm ↦ absurd hm (hno a)
      rw [hnum]; exact Submodule.zero_mem _
    | some a₀ =>
      have hm := mem_of_siteFlavorOpt_eq_some hSi
      have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hSi
      have hnum : siteNumOp i (fockBasis S) = fockBasis S := by
        simp only [siteNumOp_apply, numOp_fockBasis]
        rw [Finset.sum_eq_single a₀]
        · simp [hm]
        · intro a _ haa; rw [ite_eq_right]
          intro hm'; have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
            Finset.mem_filter.mpr ⟨hm', rfl⟩
          rw [hfi, Finset.mem_singleton] at hf
          exact haa (congr_arg (fun p ↦ (ofLex p).2) hf)
        · intro ha; exact absurd (Finset.mem_univ a₀) ha
      rw [hnum]; exact Submodule.subset_span ⟨S, hS, hcard, rfl⟩
  have horth_diff1 : fockInner ψN (blockCasimirDiffOp gen B ψSucc) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [fockInner_add_right, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [fockInner_smul_right, ha, mul_zero]) hcas_mem_succ
    rintro _ ⟨S, _, hS, rfl⟩
    exact horth_mem N ψN hψN (by omega)
  have hcas_symm : fockInner ψSucc (blockCasimirDiffOp gen B ψN) =
      fockInner (blockCasimirDiffOp gen B ψSucc) ψN := by
    have hsingle_symm : ∀ (i : V) (u v : FockSpace V N), fockInner (heisenbergDotOp gen i i u) v =
        fockInner u (heisenbergDotOp gen i i v) := fun i u v ↦ by
      refine fockInner_linearMap_eq_of_basis (heisenbergDotOp gen i i) (heisenbergDotOp gen i i)
        (fun S T ↦ ?_) u v
      have hd := fockInner_blockCasimirOp_symm gen {i} (fockBasis S) (fockBasis T)
      simpa [blockCasimirOp_def, blockGenReOp_def, blockGenImOp_def,
        heisenbergDotOp_def] using hd
    rw [blockCasimirDiffOp_def, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_add_neg,
      ← neg_one_smul ℝ (blockSingleCasimirSumOp gen B ψN), fockInner_add_right,
      fockInner_smul_right, sub_eq_add_neg,
      ← neg_one_smul ℝ (blockSingleCasimirSumOp gen B ψSucc), fockInner_add_left,
      fockInner_smul_left, ← fockInner_blockCasimirOp_symm]
    congr 2
    rw [blockSingleCasimirSumOp_def]
    simp only [LinearMap.sum_apply]
    rw [fockInner_sum_right, fockInner_sum_left]
    exact Finset.sum_congr rfl fun i _ ↦ (hsingle_symm i ψSucc ψN).symm
  have horth_diff2 : fockInner ψSucc (blockCasimirDiffOp gen B ψN) = 0 := by
    rw [hcas_symm, fockInner_symm, horth_diff1]
  have hnorm_split : fockInner (ψN + ψSucc) (ψN + ψSucc) =
      fockInner ψN ψN + fockInner ψSucc ψSucc := by
    rw [fockInner_add_left, fockInner_add_right, fockInner_add_right, horth,
      fockInner_symm ψSucc ψN, horth]
    ring
  have hcas_split : fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) =
      fockInner ψN (blockCasimirDiffOp gen B ψN) +
        fockInner ψSucc (blockCasimirDiffOp gen B ψSucc) := by
    rw [map_add, fockInner_add_left, fockInner_add_right, fockInner_add_right, horth_diff1,
      horth_diff2]
    ring
  have hN_bound := blockCasimirDiffOp_lower_bound_of_card_eq_N gen hN B hψN
  have hS_bound := blockCasimirDiffOp_lower_bound_of_card_eq_succ gen hN B hψSucc
  rw [hnorm_split, hcas_split]
  refine ⟨by linarith [hN_bound.1, hS_bound.1], ?_⟩
  rw [← hN_bound.2, ← hS_bound.2]
  constructor
  · intro heq
    exact ⟨by linarith [hN_bound.1, hS_bound.1], by linarith [hN_bound.1, hS_bound.1]⟩
  · rintro ⟨h1, h2⟩; linarith

/-- **Appendix C uniform Heisenberg lower bound (Eqs. (19)–(20), line 408)**:
for `1 ≤ N`, `J_s ≥ 0`, and any state `ψ = ψ_N + ψ_{N+1}` with `N` or `N + 1` occupied sites in
`B`,
1. the generator-dot exchange energy `(J_s / 2) ⟨ψ | ((∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2) ψ⟩` is
   bounded below by `-((N^2 - 1) / 4) J_s ⟨ψ | ψ⟩`, with equality iff the `N`-fermion part is an
   `SU(N)` flavor-singlet and the `(N + 1)`-fermion part is in the fundamental representation;
2. for `ψ` supported on single-occupancy states (`ψ_N + ψ_{N+1}`), `blockHeisenbergOp J_s B` is
   also bounded below by `-((N^2 - 1) / 4) J_s ⟨ψ | ψ⟩ - ⟨ψ | blockDensityPairOp J_s B ψ⟩`. -/
theorem block_heisenberg_casimir_lower_bound [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N) {J_s : ℝ}
    (hJ : 0 ≤ J_s) (B : Finset V) {ψN ψSucc : FockSpace V N}
    (hψN : ψN ∈ Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
      IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N ∧
      v = fockBasis S})
    (hψSucc : ψSucc ∈ fullBlockSubspace V N B) :
    -(((N : ℝ) ^ 2 - 1) / 4) * J_s * fockInner (ψN + ψSucc) (ψN + ψSucc) ≤
      ((1 / 2 : ℝ) * J_s) *
        fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) ∧
    -(((N : ℝ) ^ 2 - 1) / 4) * J_s * fockInner (ψN + ψSucc) (ψN + ψSucc) -
        fockInner (ψN + ψSucc) (blockDensityPairOp J_s B (ψN + ψSucc)) ≤
      fockInner (ψN + ψSucc) (blockHeisenbergOp J_s B (ψN + ψSucc)) ∧
    (0 < J_s →
      (((1 / 2 : ℝ) * J_s) *
          fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) =
          -(((N : ℝ) ^ 2 - 1) / 4) * J_s * fockInner (ψN + ψSucc) (ψN + ψSucc) ↔
        IsBlockFlavorSinglet gen B ψN ∧ IsBlockFundRep gen B ψSucc)) := by
  have hcas := blockCasimirDiffOp_lower_bound gen hN B hψN hψSucc
  have hdot : -(((N : ℝ) ^ 2 - 1) / 4) * J_s * fockInner (ψN + ψSucc) (ψN + ψSucc) ≤
      ((1 / 2 : ℝ) * J_s) * fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) := by
    have hmul := mul_le_mul_of_nonneg_left hcas.1 (by linarith : 0 ≤ (1 / 2 : ℝ) * J_s)
    linarith
  have hsingle_mem : ψN + ψSucc ∈ Submodule.span ℝ {v : FockSpace V N |
      ∃ S : Finset (V ×ₗ Fin N), IsSingleOccupancy S ∧ v = fockBasis S} := by
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦
          Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ Submodule.smul_mem _ _ ha) hψN
      rintro _ ⟨S, hS, _, rfl⟩; exact Submodule.subset_span ⟨S, hS, rfl⟩
    · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦
          Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ Submodule.smul_mem _ _ ha) hψSucc
      rintro _ ⟨S, hS, _, rfl⟩; exact Submodule.subset_span ⟨S, hS, rfl⟩
  have hheis_eq : blockHeisenbergOp J_s B (ψN + ψSucc) =
      ((1 / 2 : ℝ) * J_s) • blockCasimirDiffOp gen B (ψN + ψSucc) -
        blockDensityPairOp J_s B (ψN + ψSucc) := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add, map_add, map_add, smul_add, ha, hb]; abel)
      (fun r _ _ ha ↦ by rw [map_smul, map_smul, map_smul, ha, smul_comm, smul_sub])
      hsingle_mem
    rintro _ ⟨S, hS, rfl⟩
    exact blockHeisenbergOp_eq_casimir gen J_s B hS
  have hheis_inner : fockInner (ψN + ψSucc) (blockHeisenbergOp J_s B (ψN + ψSucc)) =
      ((1 / 2 : ℝ) * J_s) * fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) -
        fockInner (ψN + ψSucc) (blockDensityPairOp J_s B (ψN + ψSucc)) := by
    rw [hheis_eq, sub_eq_add_neg, ← neg_one_smul ℝ (blockDensityPairOp J_s B (ψN + ψSucc)),
      fockInner_add_right, fockInner_smul_right, fockInner_smul_right]
    ring
  refine ⟨hdot, by linarith, fun hJpos ↦ ?_⟩
  rw [← hcas.2]
  constructor
  · intro heq
    have hcoeff_ne : (1 / 2 : ℝ) * J_s ≠ 0 := by linarith
    have heq' : ((1 / 2 : ℝ) * J_s) *
        fockInner (ψN + ψSucc) (blockCasimirDiffOp gen B (ψN + ψSucc)) =
        ((1 / 2 : ℝ) * J_s) *
          (-(((N : ℝ) ^ 2 - 1) / 2) * fockInner (ψN + ψSucc) (ψN + ψSucc)) := by
      linarith
    exact mul_left_cancel₀ hcoeff_ne heq'
  · intro heq; rw [heq]; ring

end AppendixCBounds

end Papers.arxiv_2307_09500

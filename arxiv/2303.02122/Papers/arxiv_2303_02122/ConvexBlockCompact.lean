module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Martínez-Cervantes, Alejandro
   Poveda, "On the property (C) of Corson and other sequential properties of Banach spaces",
   arXiv:2303.02122v1, https://arxiv.org/abs/2303.02122v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127441. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02122.PropertyEPrime
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Property `ℰ'` Implies Weak-Star Convex Block Compact Dual Ball

This module completes the formalization of Section 2 of Gonzalo
Martínez-Cervantes and Alejandro Poveda, *"On the property (C) of Corson and other sequential
properties of Banach spaces"* (`arXiv:2303.02122v1`), proving Theorem 3: every Banach space with
property `ℰ'` has a weak-star convex block compact dual unit ball.

## Main results

All declarations reside in `namespace Papers.arxiv_2303_02122`:

- `hasWeakStarConvexBlockCompactDualBall_of_hasPropertyEPrime`: every real normed space (and in
  particular every Banach space) satisfying `HasPropertyEPrime` satisfies
  `HasWeakStarConvexBlockCompactDualBall`, proved by combining the metrizable norm-closure branch
  from `PropertyEPrime` with diagonal monotone extraction on `[0, 1]^ℕ`, Cauchy convergence of the
  sub-limit convex part `y_n^-`, weak-star normalization of the excess weights on
  `N_n = {k | λ_k^n > λ_k}`, and inductive disjoint finite-block perturbation.

## Source correspondence

- `arXiv:2303.02122v1`, Section 2 (, `main.tex:440–443, 475–542`):
  - Theorem 3 (, including equations
     at `main.tex:490–493` and  at
    `main.tex:496–499`): `hasWeakStarConvexBlockCompactDualBall_of_hasPropertyEPrime`.

## Formalization Notes

None.

All proofs in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02122

open Filter Set
open scoped Topology

/-! ### Diagonalization and finite/tail sum helpers -/

/-- Norm convergence to `0` in `StrongDual ℝ X` implies weak-star convergence to `0` in
`WeakDual ℝ X`. -/
private theorem tendsto_toWeakDual_zero_of_tendsto_zero
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → StrongDual ℝ X} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 0) := by
  have h0 := NormedSpace.Dual.toWeakDual_continuous.tendsto (0 : StrongDual ℝ X)
  rw [map_zero] at h0
  exact h0.comp hu

/-- Convergence of a finite sum of convergent sequences in a topological additive monoid. -/
private theorem tendsto_sum {α ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hit] using h1.add h2

/-- A convergent real sequence `f → c` admits a strictly increasing index map `g` along which
`f ∘ g` is either strictly decreasing above `c` or nondecreasing at or below `c`. -/
private theorem exists_strictAnti_gt_or_monotone_le_of_tendsto
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ((StrictAnti (f ∘ g) ∧ ∀ m, c < f (g m)) ∨ (Monotone (f ∘ g) ∧ ∀ m, f (g m) ≤ c)) := by
  by_cases hgt : ∃ᶠ n in atTop, c < f n
  · obtain ⟨n₀, hn₀⟩ := hgt.exists
    have hstep : ∀ p : {n : ℕ // c < f n},
        ∃ n' : ℕ, p.1 < n' ∧ c < f n' ∧ f n' < f p.1 := by
      intro p
      have hev1 : ∀ᶠ n in atTop, f n < f p.1 := hf.eventually (Iio_mem_nhds p.2)
      have hev2 : ∀ᶠ n in atTop, p.1 < n := eventually_gt_atTop p.1
      obtain ⟨n', hc_lt, hlt_fp, hp_lt⟩ := (hgt.and_eventually (hev1.and hev2)).exists
      exact ⟨n', hp_lt, hc_lt, hlt_fp⟩
    choose next hnext_idx hnext_gt hnext_lt using hstep
    let step : {n : ℕ // c < f n} → {n : ℕ // c < f n} := fun p ↦ ⟨next p, hnext_gt p⟩
    let pSeq : ℕ → {n : ℕ // c < f n} := fun m ↦ step^[m] ⟨n₀, hn₀⟩
    have hp_succ : ∀ m, pSeq (m + 1) = step (pSeq m) := fun m ↦
      Function.iterate_succ_apply' step m ⟨n₀, hn₀⟩
    refine ⟨fun m ↦ (pSeq m).1, strictMono_nat_of_lt_succ fun m ↦ ?_,
      Or.inl ⟨strictAnti_nat_of_succ_lt fun m ↦ ?_, fun m ↦ (pSeq m).2⟩⟩
    · rw [hp_succ m]
      exact hnext_idx (pSeq m)
    · dsimp only [Function.comp_apply]
      rw [hp_succ m]
      exact hnext_lt (pSeq m)
  · have hle_ev : ∀ᶠ n in atTop, f n ≤ c := by
      simpa only [not_frequently, not_lt] using hgt
    by_cases hlt : ∃ᶠ n in atTop, f n < c
    · obtain ⟨n₀, hn₀⟩ := hlt.exists
      have hstep : ∀ p : {n : ℕ // f n < c},
          ∃ n' : ℕ, p.1 < n' ∧ f n' < c ∧ f p.1 < f n' := by
        intro p
        have hev1 : ∀ᶠ n in atTop, f p.1 < f n := hf.eventually (Ioi_mem_nhds p.2)
        have hev2 : ∀ᶠ n in atTop, p.1 < n := eventually_gt_atTop p.1
        obtain ⟨n', hlt_c, hfp_lt, hp_lt⟩ := (hlt.and_eventually (hev1.and hev2)).exists
        exact ⟨n', hp_lt, hlt_c, hfp_lt⟩
      choose next hnext_idx hnext_lt_c hnext_gt using hstep
      let step : {n : ℕ // f n < c} → {n : ℕ // f n < c} := fun p ↦ ⟨next p, hnext_lt_c p⟩
      let pSeq : ℕ → {n : ℕ // f n < c} := fun m ↦ step^[m] ⟨n₀, hn₀⟩
      have hp_succ : ∀ m, pSeq (m + 1) = step (pSeq m) := fun m ↦
        Function.iterate_succ_apply' step m ⟨n₀, hn₀⟩
      refine ⟨fun m ↦ (pSeq m).1, strictMono_nat_of_lt_succ fun m ↦ ?_,
        Or.inr ⟨(strictMono_nat_of_lt_succ fun m ↦ ?_).monotone,
          fun m ↦ (pSeq m).2.le⟩⟩
      · rw [hp_succ m]
        exact hnext_idx (pSeq m)
      · dsimp only [Function.comp_apply]
        rw [hp_succ m]
        exact hnext_gt (pSeq m)
    · have hge_ev : ∀ᶠ n in atTop, c ≤ f n := by
        simpa only [not_frequently, not_lt] using hlt
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hle_ev.and hge_ev)
      refine ⟨fun m ↦ N₀ + m, fun m₁ m₂ hm ↦ Nat.add_lt_add_left hm N₀, Or.inr ⟨?_, ?_⟩⟩
      · intro m₁ m₂ _
        have h1 : f (N₀ + m₁) = c := le_antisymm (hN₀ _ (Nat.le_add_right N₀ m₁)).1
          (hN₀ _ (Nat.le_add_right N₀ m₁)).2
        have h2 : f (N₀ + m₂) = c := le_antisymm (hN₀ _ (Nat.le_add_right N₀ m₂)).1
          (hN₀ _ (Nat.le_add_right N₀ m₂)).2
        dsimp only [Function.comp_apply]
        linarith
      · intro m
        exact (hN₀ _ (Nat.le_add_right N₀ m)).1

/-- Diagonalization lemma: given real sequences `(a n k)_n` converging coordinatewise to `L k`,
there exists a strictly increasing map `φ : ℕ → ℕ` along which every coordinate sequence is
eventually monotone and the strict inequality `L k < a (φ n) k` has eventually constant truth
value. -/
private theorem exists_diagonal_eventually_monotone
    {a : ℕ → ℕ → ℝ} {L : ℕ → ℝ} (ha : ∀ k, Tendsto (fun n ↦ a n k) atTop (𝓝 (L k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ((∃ N, Antitone fun m ↦ a (φ (N + m)) k) ∧ (∀ᶠ n in atTop, L k < a (φ n) k)) ∨
        ((∃ N, Monotone fun m ↦ a (φ (N + m)) k) ∧ (∀ᶠ n in atTop, a (φ n) k ≤ L k)) := by
  have hchoice : ∀ (k : ℕ) (h : {ψ : ℕ → ℕ // StrictMono ψ}),
      ∃ g : ℕ → ℕ, StrictMono g ∧
        ((StrictAnti (fun m ↦ a (h.1 (g m)) k) ∧ ∀ m, L k < a (h.1 (g m)) k) ∨
          (Monotone (fun m ↦ a (h.1 (g m)) k) ∧ ∀ m, a (h.1 (g m)) k ≤ L k)) :=
    fun k h ↦ exists_strictAnti_gt_or_monotone_le_of_tendsto ((ha k).comp h.2.tendsto_atTop)
  choose g hg_strict hg_prop using hchoice
  let Ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k hk ↦ ⟨hk.1 ∘ g k hk, hk.2.comp (hg_strict k hk)⟩
  have hΨ_succ : ∀ k, (Ψ (k + 1)).1 = (Ψ k).1 ∘ g k (Ψ k) := fun _ ↦ rfl
  let φ : ℕ → ℕ := fun n ↦ (Ψ n).1 n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    dsimp only [φ]
    rw [hΨ_succ n, Function.comp_apply]
    have hle : n + 1 ≤ g n (Ψ n) (n + 1) := (hg_strict n (Ψ n)).id_le (n + 1)
    exact (Ψ n).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
  refine ⟨φ, hφ_strict, fun k ↦ ?_⟩
  let tail : ∀ d : ℕ, {t : ℕ → ℕ // StrictMono t} :=
    Nat.rec ⟨id, strictMono_id⟩ fun d hd ↦
      ⟨hd.1 ∘ g (k + 1 + d) (Ψ (k + 1 + d)),
        hd.2.comp (hg_strict (k + 1 + d) (Ψ (k + 1 + d)))⟩
  have htail_eq : ∀ d, (Ψ (k + 1 + d)).1 = (Ψ (k + 1)).1 ∘ (tail d).1 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      change (Ψ (k + 1 + d + 1)).1 = (Ψ (k + 1)).1 ∘ ((tail d).1 ∘ g (k + 1 + d) (Ψ (k + 1 + d)))
      rw [hΨ_succ (k + 1 + d), ih]
      rfl
  let τ : ℕ → ℕ := fun d ↦ (tail d).1 (k + 1 + d)
  have hτ_strict : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun d ↦ ?_
    dsimp only [τ]
    change (tail d).1 (k + 1 + d) <
      (tail d).1 (g (k + 1 + d) (Ψ (k + 1 + d)) (k + 1 + d + 1))
    have hle : k + 1 + d + 1 ≤ g (k + 1 + d) (Ψ (k + 1 + d)) (k + 1 + d + 1) :=
      (hg_strict (k + 1 + d) (Ψ (k + 1 + d))).id_le _
    exact (tail d).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle)
  have hφ_factor : ∀ d, φ (k + 1 + d) = (Ψ (k + 1)).1 (τ d) := fun d ↦
    congr_fun (htail_eq d) (k + 1 + d)
  rcases hg_prop k (Ψ k) with ⟨hsa, hgt_all⟩ | ⟨hmo, hle_all⟩
  · refine Or.inl ⟨⟨k + 1, ?_⟩, eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩⟩
    · have hcomp : (fun m ↦ a (φ (k + 1 + m)) k) =
          (fun m ↦ a ((Ψ (k + 1)).1 m) k) ∘ τ := by
        ext m
        simp [hφ_factor m]
      rw [hcomp]
      exact (hsa.comp_strictMono hτ_strict).antitone
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hφ_factor d]
      exact hgt_all (τ d)
  · refine Or.inr ⟨⟨k + 1, ?_⟩, eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩⟩
    · have hcomp : (fun m ↦ a (φ (k + 1 + m)) k) =
          (fun m ↦ a ((Ψ (k + 1)).1 m) k) ∘ τ := by
        ext m
        simp [hφ_factor m]
      rw [hcomp]
      exact hmo.comp hτ_strict.monotone
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hφ_factor d]
      exact hle_all (τ d)

/-- Splitting a finite sum supported inside `F` into `Finset.range K` and `F \ Finset.range K`. -/
private theorem sum_eq_sum_range_add_sum_sdiff {E : Type*} [AddCommMonoid E]
    (F : Finset ℕ) (K : ℕ) (g : ℕ → E) (hg : ∀ k ∉ F, g k = 0) :
    ∑ k ∈ F, g k = ∑ k ∈ Finset.range K, g k + ∑ k ∈ F \ Finset.range K, g k := by
  have hinter : ∑ k ∈ Finset.range K, g k = ∑ k ∈ F ∩ Finset.range K, g k := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun k hkR hkI ↦ ?_
    exact hg k fun hkF ↦ hkI (Finset.mem_inter.mpr ⟨hkF, hkR⟩)
  have hsdiff : F \ (F ∩ Finset.range K) = F \ Finset.range K := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
    exact ⟨fun ⟨hkF, himp⟩ ↦ ⟨hkF, himp hkF⟩, fun ⟨hkF, hkR⟩ ↦ ⟨hkF, fun _ ↦ hkR⟩⟩
  have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := F) (s₂ := Finset.range K)) (f := g)
  rw [hsdiff, add_comm, ← hinter] at h
  exact h.symm

/-- Tail bound for a summable nonnegative real sequence: any finite sum over indices `≥ K` is at
most `∑' j, L (j + K)`. -/
private theorem sum_le_tsum_nat_add_of_forall_ge
    {L : ℕ → ℝ} (hL0 : ∀ k, 0 ≤ L k) (hL_sum : Summable L) (K : ℕ)
    {S : Finset ℕ} (hS : ∀ k ∈ S, K ≤ k) :
    ∑ k ∈ S, L k ≤ ∑' j, L (j + K) := by
  have hshift_sum : Summable (fun j ↦ L (j + K)) :=
    (summable_nat_add_iff K).mpr hL_sum
  have hinj : Set.InjOn (fun k ↦ k - K) ↑S := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := hS k₁ hk₁
    have h2 := hS k₂ hk₂
    omega
  have heq : ∑ k ∈ S, L k = ∑ j ∈ S.image (fun k ↦ k - K), L (j + K) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK := hS k hk
    congr 1
    omega
  rw [heq]
  exact hshift_sum.sum_le_tsum _ fun j _ ↦ hL0 (j + K)

/-- For a summable real sequence `L`, the tail sums `∑' j, L (j + K)` converge to `0` as
`K → ∞`. -/
private theorem tendsto_tsum_nat_add_zero {L : ℕ → ℝ} (hL_sum : Summable L) :
    Tendsto (fun K ↦ ∑' j, L (j + K)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∑' k, L k)).sub hL_sum.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  refine h.congr fun K ↦ ?_
  have hsplit := hL_sum.sum_add_tsum_nat_add K
  linarith

/-- Finite conjunction of `Eventually` properties indexed by a `Finset`. -/
private theorem eventually_forall_finset {α ι : Type*} {l : Filter α} {s : Finset ι}
    {P : ι → α → Prop} (h : ∀ i ∈ s, ∀ᶠ n in l, P i n) :
    ∀ᶠ n in l, ∀ i ∈ s, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)
  | insert a t _ ih =>
    have ha : ∀ᶠ n in l, P a n := h a (Finset.mem_insert_self a t)
    have ht : ∀ᶠ n in l, ∀ i ∈ t, P i n :=
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine (ha.and ht).mono fun n ⟨hna, hnt⟩ i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hna
    · exact hnt i hit

/-- Operator-norm bound for a finite linear combination of unit-ball vectors. -/
private theorem norm_sum_smul_le_sum_abs {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} (hx : ∀ k, ‖x k‖ ≤ 1) (S : Finset ℕ) (w : ℕ → ℝ) :
    ‖∑ k ∈ S, w k • x k‖ ≤ ∑ k ∈ S, |w k| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx k)

/-! ### Decomposition, Cauchyness, normalization, and block perturbation steps -/

/-- If convex combinations `y n = ∑ k ∈ F n, lam n k • x k` in `C` converge weak-star to a point
`xStar ∉ StrongDual.toWeakDual '' closure C` and `lam n k → L k` coordinatewise, then `L` is
summable and `∑' k, L k < 1`. -/
private theorem summable_and_tsum_lt_one_of_not_mem_normClosure
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → StrongDual ℝ X} (hx : ∀ k, ‖x k‖ ≤ 1)
    {C : Set (StrongDual ℝ X)} {xStar : WeakDual ℝ X}
    (hxStar_not_cl : xStar ∉ StrongDual.toWeakDual '' closure C)
    {y : ℕ → StrongDual ℝ X} (hy_C : ∀ n, y n ∈ C)
    (hy_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (y n)) atTop (𝓝 xStar))
    {F : ℕ → Finset ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam_Icc : ∀ n k, lam n k ∈ Set.Icc (0 : ℝ) 1)
    (hlam_zero : ∀ n, ∀ k ∉ F n, lam n k = 0)
    (hlam_sum : ∀ n, ∑ k ∈ F n, lam n k = 1)
    (hy_comb : ∀ n, y n = ∑ k ∈ F n, lam n k • x k)
    {L : ℕ → ℝ} (hL_Icc : ∀ k, L k ∈ Set.Icc (0 : ℝ) 1)
    (hlam_lim : ∀ k, Tendsto (fun n ↦ lam n k) atTop (𝓝 (L k))) :
    Summable L ∧ ∑' k, L k < 1 := by
  have hL_range_le : ∀ m, ∑ k ∈ Finset.range m, L k ≤ 1 := by
    intro m
    have hlim_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range m, lam n k) atTop
        (𝓝 (∑ k ∈ Finset.range m, L k)) :=
      tendsto_sum _ fun k _ ↦ hlam_lim k
    refine le_of_tendsto' hlim_sum fun n ↦ ?_
    have hsp := sum_eq_sum_range_add_sum_sdiff (F n) m (lam n) (hlam_zero n)
    have hnonneg : 0 ≤ ∑ k ∈ F n \ Finset.range m, lam n k :=
      Finset.sum_nonneg fun k _ ↦ (hlam_Icc n k).1
    linarith [hlam_sum n]
  have hL_sum : Summable L :=
    summable_of_sum_range_le (fun k ↦ (hL_Icc k).1) hL_range_le
  have hL_tsum_le : ∑' k, L k ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun k ↦ (hL_Icc k).1) hL_range_le
  refine ⟨hL_sum, ?_⟩
  rcases lt_or_eq_of_le hL_tsum_le with hlt | heq1
  · exact hlt
  · exfalso
    have hLx_sum : Summable (fun k ↦ L k • x k) := by
      refine Summable.of_norm_bounded hL_sum fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hL_Icc k).1]
      exact mul_le_of_le_one_right (hL_Icc k).1 (hx k)
    let sLim : StrongDual ℝ X := ∑' k, L k • x k
    have hy_norm_lim : Tendsto y atTop (𝓝 sLim) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpartial : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, L k) atTop (𝓝 1) := by
        rw [← heq1]
        exact hL_sum.hasSum.tendsto_sum_nat
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpartial (ε / 4) (by positivity)
      have hK_tail : 1 - ∑ k ∈ Finset.range K, L k < ε / 4 := by
        have h := hK K le_rfl
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hL_range_le K))] at h
        exact h
      have hfin_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, |lam n k - L k|) atTop (𝓝 0) := by
        have h := tendsto_sum (Finset.range K) (g := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
          simpa using ((hlam_lim k).sub_const (L k)).abs
        simpa using h
      have hsumK_lim : Tendsto (fun n ↦ 1 - ∑ k ∈ Finset.range K, lam n k) atTop
          (𝓝 (1 - ∑ k ∈ Finset.range K, L k)) :=
        tendsto_const_nhds.sub (tendsto_sum _ fun k _ ↦ hlam_lim k)
      have hevA : ∀ᶠ n in atTop, ∑ k ∈ Finset.range K, |lam n k - L k| < ε / 2 :=
        hfin_lim.eventually (Iio_mem_nhds (by positivity))
      have hevB : ∀ᶠ n in atTop, 1 - ∑ k ∈ Finset.range K, lam n k < ε / 4 :=
        hsumK_lim.eventually (Iio_mem_nhds hK_tail)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hevA.and hevB)
      refine ⟨N₁, fun n hn ↦ ?_⟩
      obtain ⟨hA, hB⟩ := hN₁ n hn
      rw [dist_eq_norm]
      have hy_split : y n = ∑ k ∈ Finset.range K, lam n k • x k +
          ∑ k ∈ F n \ Finset.range K, lam n k • x k := by
        rw [hy_comb n]
        exact sum_eq_sum_range_add_sum_sdiff (F n) K
          (fun k ↦ lam n k • x k) fun k hk ↦ by simp [hlam_zero n k hk]
      have hscalar_split : ∑ k ∈ F n \ Finset.range K, lam n k =
          1 - ∑ k ∈ Finset.range K, lam n k := by
        have hsp := sum_eq_sum_range_add_sum_sdiff (F n) K (lam n) (hlam_zero n)
        linarith [hlam_sum n]
      have hs_split : sLim = ∑ k ∈ Finset.range K, L k • x k +
          ∑' j, L (j + K) • x (j + K) :=
        (hLx_sum.sum_add_tsum_nat_add K).symm
      have hL_tail_eq : ∑' j, L (j + K) = 1 - ∑ k ∈ Finset.range K, L k := by
        have h := hL_sum.sum_add_tsum_nat_add K
        linarith
      have hst_norm : ‖∑' j, L (j + K) • x (j + K)‖ ≤ ∑' j, L (j + K) := by
        have hsh : Summable (fun j ↦ L (j + K)) := (summable_nat_add_iff K).mpr hL_sum
        refine tsum_of_norm_bounded hsh.hasSum fun j ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hL_Icc (j + K)).1]
        exact mul_le_of_le_one_right (hL_Icc (j + K)).1 (hx (j + K))
      have hmid_norm := norm_sum_smul_le_sum_abs hx (Finset.range K) (fun k ↦ lam n k - L k)
      have htail_yn : ‖∑ k ∈ F n \ Finset.range K, lam n k • x k‖ ≤
          ∑ k ∈ F n \ Finset.range K, lam n k := by
        refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_of_nonneg (hlam_Icc n k).1]
      have hrew : y n - sLim =
          ∑ k ∈ Finset.range K, (lam n k - L k) • x k +
            ∑ k ∈ F n \ Finset.range K, lam n k • x k -
              ∑' j, L (j + K) • x (j + K) := by
        rw [hy_split, hs_split]
        have hdiff_sum : ∑ k ∈ Finset.range K, lam n k • x k -
            ∑ k ∈ Finset.range K, L k • x k =
            ∑ k ∈ Finset.range K, (lam n k - L k) • x k := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
        rw [← hdiff_sum]
        abel
      rw [hrew]
      have htri1 : ‖∑ k ∈ Finset.range K, (lam n k - L k) • x k +
          ∑ k ∈ F n \ Finset.range K, lam n k • x k -
            ∑' j, L (j + K) • x (j + K)‖ ≤
          ‖∑ k ∈ Finset.range K, (lam n k - L k) • x k‖ +
            ‖∑ k ∈ F n \ Finset.range K, lam n k • x k‖ +
              ‖∑' j, L (j + K) • x (j + K)‖ := by
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_add_le
          (∑ k ∈ Finset.range K, (lam n k - L k) • x k)
          (∑ k ∈ F n \ Finset.range K, lam n k • x k)]
      linarith
    have hsLim_cl : sLim ∈ closure C :=
      mem_closure_of_tendsto hy_norm_lim (Filter.Eventually.of_forall hy_C)
    have hw_lim1 : Tendsto (fun n ↦ StrongDual.toWeakDual (y n)) atTop
        (𝓝 (StrongDual.toWeakDual sLim)) :=
      (NormedSpace.Dual.toWeakDual_continuous.tendsto sLim).comp hy_norm_lim
    have hxStar_eq : xStar = StrongDual.toWeakDual sLim :=
      tendsto_nhds_unique hy_lim hw_lim1
    exact hxStar_not_cl ⟨sLim, hsLim_cl, hxStar_eq.symm⟩

/-- Operator-norm Cauchyness of the sub-limit part `y_n^- = ∑_{k ∈ F_n \ N_n} λ_k^n • x_k` once
membership in `N_n` has stabilized coordinatewise to `M`. -/
private theorem cauchySeq_yMinus_of_eventually_const_mem
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → StrongDual ℝ X} (hx : ∀ k, ‖x k‖ ≤ 1)
    {F N : ℕ → Finset ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam_nonneg : ∀ n k, 0 ≤ lam n k)
    (hlam_zero : ∀ n, ∀ k ∉ F n, lam n k = 0)
    {L : ℕ → ℝ} (hL_nonneg : ∀ k, 0 ≤ L k) (hL_sum : Summable L)
    (hlam_lim : ∀ k, Tendsto (fun n ↦ lam n k) atTop (𝓝 (L k)))
    (hmem_N : ∀ n k, k ∈ N n ↔ L k < lam n k)
    {M : Set ℕ} (hev_N_iff_M : ∀ k, ∀ᶠ n in atTop, (k ∈ N n ↔ k ∈ M)) :
    CauchySeq (fun n ↦ ∑ k ∈ F n \ N n, lam n k • x k) := by
  let yMinus : ℕ → StrongDual ℝ X := fun n ↦ ∑ k ∈ F n \ N n, lam n k • x k
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_tsum_nat_add_zero hL_sum).eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  have hK₀_tail : ∑' j, L (j + K₀) < ε / 4 := hK₀ K₀ le_rfl
  let δ₀ : ℝ := ε / (2 * (K₀ + 1 : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hev_all_M : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K₀, (k ∈ N n ↔ k ∈ M) :=
    eventually_forall_finset fun k _ ↦ hev_N_iff_M k
  have hev_all_close : ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range K₀, |lam n k - L k| < δ₀ / 2 := by
    refine eventually_forall_finset fun k _ ↦ ?_
    have hk := ((hlam_lim k).sub_const (L k)).abs
    rw [sub_self, abs_zero] at hk
    exact hk.eventually (Iio_mem_nhds (half_pos hδ₀_pos))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hev_all_M.and hev_all_close)
  refine ⟨k₁, fun n hn m hm ↦ ?_⟩
  obtain ⟨hnM, hnC⟩ := hk₁ n hn
  obtain ⟨hmM, hmC⟩ := hk₁ m hm
  let μ : ℕ → ℕ → ℝ := fun r k ↦ if k ∈ N r then 0 else lam r k
  have hyMinus_decomp : ∀ r, yMinus r =
      ∑ k ∈ Finset.range K₀, μ r k • x k +
        ∑ k ∈ (F r \ N r) \ Finset.range K₀, lam r k • x k := by
    intro r
    have hμ_eq : yMinus r = ∑ k ∈ F r \ N r, μ r k • x k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [μ, (Finset.mem_sdiff.mp hk).2]
    rw [hμ_eq, sum_eq_sum_range_add_sum_sdiff (F r \ N r) K₀ (fun k ↦ μ r k • x k)]
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ∉ N r := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
      simp [μ, hkN]
    · intro k hk
      dsimp only [μ]
      split_ifs with hkN
      · simp
      · have hkF : k ∉ F r := fun hF ↦ hk (Finset.mem_sdiff.mpr ⟨hF, hkN⟩)
        simp [hlam_zero r k hkF]
  have hhead_bound : ‖∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k‖ < ε / 2 := by
    have h1 : ‖∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k‖ ≤
        ∑ k ∈ Finset.range K₀, |lam n k - lam m k| := by
      refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hiff : k ∈ N n ↔ k ∈ N m := (hnM k hk).trans (hmM k hk).symm
      by_cases hkN : k ∈ N n
      · simp [μ, hkN, hiff.mp hkN]
      · simp [μ, hkN, show k ∉ N m from fun h ↦ hkN (hiff.mpr h)]
    have h2 : ∑ k ∈ Finset.range K₀, |lam n k - lam m k| < ε / 2 := by
      have hterm : ∀ k ∈ Finset.range K₀, |lam n k - lam m k| ≤ δ₀ := by
        intro k hk
        have htri : |lam n k - lam m k| ≤ |lam n k - L k| + |lam m k - L k| := by
          have heq : lam n k - lam m k = (lam n k - L k) - (lam m k - L k) := by ring
          rw [heq]
          exact abs_sub _ _
        linarith [hnC k hk, hmC k hk, add_halves δ₀]
      calc
        ∑ k ∈ Finset.range K₀, |lam n k - lam m k| ≤
            ∑ _k ∈ Finset.range K₀, δ₀ := Finset.sum_le_sum hterm
        _ = (K₀ : ℝ) * δ₀ := by simp
        _ < (K₀ + 1 : ℝ) * δ₀ := by
          refine mul_lt_mul_of_pos_right ?_ hδ₀_pos
          linarith
        _ = ε / 2 := by
          dsimp only [δ₀]
          have hne : (K₀ + 1 : ℝ) ≠ 0 := by positivity
          field_simp
    exact h1.trans_lt h2
  have htail_bound : ∀ r,
      ‖∑ k ∈ (F r \ N r) \ Finset.range K₀, lam r k • x k‖ < ε / 4 := by
    intro r
    have h1 : ‖∑ k ∈ (F r \ N r) \ Finset.range K₀, lam r k • x k‖ ≤
        ∑ k ∈ (F r \ N r) \ Finset.range K₀, L k := by
      refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [abs_of_nonneg (hlam_nonneg r k)]
      have hkNotN : k ∉ N r := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
      exact not_lt.mp fun hlt ↦ hkNotN ((hmem_N r k).mpr hlt)
    have h2 : ∑ k ∈ (F r \ N r) \ Finset.range K₀, L k ≤ ∑' j, L (j + K₀) :=
      sum_le_tsum_nat_add_of_forall_ge hL_nonneg hL_sum K₀ fun k hk ↦
        Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2)
    exact (h1.trans h2).trans_lt hK₀_tail
  change dist (yMinus n) (yMinus m) < ε
  rw [dist_eq_norm, hyMinus_decomp n, hyMinus_decomp m]
  have hrew : (∑ k ∈ Finset.range K₀, μ n k • x k +
      ∑ k ∈ (F n \ N n) \ Finset.range K₀, lam n k • x k) -
      (∑ k ∈ Finset.range K₀, μ m k • x k +
        ∑ k ∈ (F m \ N m) \ Finset.range K₀, lam m k • x k) =
      ∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k +
        ∑ k ∈ (F n \ N n) \ Finset.range K₀, lam n k • x k -
          ∑ k ∈ (F m \ N m) \ Finset.range K₀, lam m k • x k := by
    have hdiff_sum : ∑ k ∈ Finset.range K₀, μ n k • x k -
        ∑ k ∈ Finset.range K₀, μ m k • x k =
        ∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
    rw [← hdiff_sum]
    abel
  rw [hrew]
  have htri : ‖∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k +
      ∑ k ∈ (F n \ N n) \ Finset.range K₀, lam n k • x k -
        ∑ k ∈ (F m \ N m) \ Finset.range K₀, lam m k • x k‖ ≤
      ‖∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k‖ +
        ‖∑ k ∈ (F n \ N n) \ Finset.range K₀, lam n k • x k‖ +
          ‖∑ k ∈ (F m \ N m) \ Finset.range K₀, lam m k • x k‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le
      (∑ k ∈ Finset.range K₀, (μ n k - μ m k) • x k)
      (∑ k ∈ (F n \ N n) \ Finset.range K₀, lam n k • x k)]
  linarith [htail_bound n, htail_bound m]

/-- Weak-star convergence of the normalized excess sequence
`z_n = (s_n)⁻¹ • ∑_{k ∈ N_n} (λ_k^n - L_k) • x_k` once `y_n^+` converges weak-star and `s_n → λ'`.
-/
private theorem exists_tendsto_normalized_positive_part
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → StrongDual ℝ X} (hx : ∀ k, ‖x k‖ ≤ 1)
    {N : ℕ → Finset ℕ} {lam : ℕ → ℕ → ℝ}
    {L : ℕ → ℝ} (hL_Icc : ∀ k, L k ∈ Set.Icc (0 : ℝ) 1) (hL_sum : Summable L)
    {M : Set ℕ} (hev_N_iff_M : ∀ k, ∀ᶠ n in atTop, (k ∈ N n ↔ k ∈ M))
    {s : ℕ → ℝ} {lam' : ℝ} (hlam'_pos : 0 < lam') (hs_lim : Tendsto s atTop (𝓝 lam'))
    {wPlus : WeakDual ℝ X}
    (hyPlus_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (∑ k ∈ N n, lam n k • x k))
      atTop (𝓝 wPlus)) :
    ∃ zLim : WeakDual ℝ X,
      Tendsto (fun n ↦ StrongDual.toWeakDual ((s n)⁻¹ • ∑ k ∈ N n, (lam n k - L k) • x k))
        atTop (𝓝 zLim) := by
  classical
  let LM : ℕ → ℝ := fun k ↦ if k ∈ M then L k else 0
  have hLM_nonneg : ∀ k, 0 ≤ LM k := fun k ↦ by
    dsimp only [LM]
    split_ifs <;> [exact (hL_Icc k).1; exact le_rfl]
  have hLM_le : ∀ k, LM k ≤ L k := fun k ↦ by
    dsimp only [LM]
    split_ifs <;> [exact le_rfl; exact (hL_Icc k).1]
  have hLMx_sum : Summable (fun k ↦ LM k • x k) := by
    refine Summable.of_norm_bounded hL_sum fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hLM_nonneg k)]
    exact (mul_le_of_le_one_right (hLM_nonneg k) (hx k)).trans (hLM_le k)
  let sM : StrongDual ℝ X := ∑' k, LM k • x k
  have hwM_norm_lim : Tendsto (fun n ↦ ∑ k ∈ N n, L k • x k) atTop (𝓝 sM) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((tendsto_tsum_nat_add_zero hL_sum).eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
    have hK₀_tail : ∑' j, L (j + K₀) < ε / 2 := hK₀ K₀ le_rfl
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
      (eventually_forall_finset fun k (_ : k ∈ Finset.range K₀) ↦ hev_N_iff_M k)
    refine ⟨k₁, fun n hn ↦ ?_⟩
    have hnM := hk₁ n hn
    let gN : ℕ → StrongDual ℝ X := fun k ↦ if k ∈ N n then L k • x k else 0
    have hw_split : ∑ k ∈ N n, L k • x k =
        ∑ k ∈ Finset.range K₀, LM k • x k + ∑ k ∈ N n \ Finset.range K₀, L k • x k := by
      have hN_eq : ∑ k ∈ N n, L k • x k = ∑ k ∈ N n, gN k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [gN, hk]
      rw [hN_eq, sum_eq_sum_range_add_sum_sdiff (N n) K₀ gN (fun k hk ↦ by simp [gN, hk])]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [gN, LM]
        by_cases hkN : k ∈ N n
        · simp [hkN, (hnM k hk).mp hkN]
        · simp [hkN, show k ∉ M from fun hm ↦ hkN ((hnM k hk).mpr hm)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [gN, (Finset.mem_sdiff.mp hk).1]
    have hsM_split : sM = ∑ k ∈ Finset.range K₀, LM k • x k +
        ∑' j, LM (j + K₀) • x (j + K₀) :=
      (hLMx_sum.sum_add_tsum_nat_add K₀).symm
    rw [dist_eq_norm, hw_split, hsM_split, add_sub_add_left_eq_sub]
    have hb1 : ‖∑ k ∈ N n \ Finset.range K₀, L k • x k‖ < ε / 2 := by
      have h1 : ‖∑ k ∈ N n \ Finset.range K₀, L k • x k‖ ≤
          ∑ k ∈ N n \ Finset.range K₀, L k := by
        refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_of_nonneg (hL_Icc k).1]
      have h2 : ∑ k ∈ N n \ Finset.range K₀, L k ≤ ∑' j, L (j + K₀) :=
        sum_le_tsum_nat_add_of_forall_ge (fun k ↦ (hL_Icc k).1) hL_sum K₀ fun k hk ↦
          Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2)
      exact (h1.trans h2).trans_lt hK₀_tail
    have hb2 : ‖∑' j, LM (j + K₀) • x (j + K₀)‖ < ε / 2 := by
      have hsh : Summable (fun j ↦ L (j + K₀)) := (summable_nat_add_iff K₀).mpr hL_sum
      have h1 : ‖∑' j, LM (j + K₀) • x (j + K₀)‖ ≤ ∑' j, L (j + K₀) := by
        refine tsum_of_norm_bounded hsh.hasSum fun j ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hLM_nonneg _)]
        exact (mul_le_of_le_one_right (hLM_nonneg _) (hx _)).trans (hLM_le _)
      exact h1.trans_lt hK₀_tail
    exact (norm_sub_le _ _).trans_lt (by linarith)
  refine ⟨lam'⁻¹ • (wPlus - StrongDual.toWeakDual sM), ?_⟩
  have hwM_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (∑ k ∈ N n, L k • x k)) atTop
      (𝓝 (StrongDual.toWeakDual sM)) :=
    (NormedSpace.Dual.toWeakDual_continuous.tendsto sM).comp hwM_norm_lim
  have hsub_lim := hyPlus_lim.sub hwM_weak
  have hinv_lim : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 lam'⁻¹) :=
    hs_lim.inv₀ hlam'_pos.ne'
  refine (hinv_lim.smul hsub_lim).congr fun n ↦ ?_
  rw [map_smul, ← map_sub, ← Finset.sum_sub_distrib]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm

/-- Inductive disjoint-block perturbation: if `z n = ∑ k ∈ N n, β n k • x k` converges weak-star
to `zLim` with convex weights `β n k ∈ [0, 1]` summing to `1` on `N n` and tending coordinatewise
to `0`, then `x` admits a convex block subsequence `u` converging weak-star to `zLim`. -/
private theorem exists_convexBlockSubsequence_of_normalized_tendsto
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → StrongDual ℝ X} (hx : ∀ k, ‖x k‖ ≤ 1)
    {z : ℕ → StrongDual ℝ X} {zLim : WeakDual ℝ X}
    (hz_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (z n)) atTop (𝓝 zLim))
    {N : ℕ → Finset ℕ} {β : ℕ → ℕ → ℝ}
    (hβ_Icc : ∀ n k, β n k ∈ Set.Icc (0 : ℝ) 1)
    (hβ_sum_N : ∀ n, ∑ k ∈ N n, β n k = 1)
    (hz_eq_β : ∀ n, z n = ∑ k ∈ N n, β n k • x k)
    (hβ_tendsto_zero : ∀ k, Tendsto (fun n ↦ β n k) atTop (𝓝 0)) :
    ∃ u : ℕ → StrongDual ℝ X,
      IsConvexBlockSubsequence x u ∧
        Tendsto (fun r ↦ StrongDual.toWeakDual (u r)) atTop (𝓝 zLim) := by
  have hN0_ne : (N 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h := hβ_sum_N 0
    simp [h0] at h
  have hstep_block : ∀ (r : ℕ) (p : {q : ℕ × Finset ℕ // q.2.Nonempty}),
      ∃ (m : ℕ) (J : Finset ℕ) (hJ : J.Nonempty),
        p.1.1 < m ∧ J ⊆ N m ∧ p.1.2.max' p.2 < J.min' hJ ∧
          1 - (1 / 2 : ℝ) ^ (r + 2) < ∑ k ∈ J, β m k := by
    intro r p
    let M_r : ℕ := p.1.2.max' p.2
    have hfin_zero : Tendsto (fun m ↦ ∑ k ∈ Finset.range (M_r + 1), β m k) atTop (𝓝 0) := by
      simpa using tendsto_sum (Finset.range (M_r + 1)) fun k _ ↦ hβ_tendsto_zero k
    have hev_small : ∀ᶠ m in atTop,
        ∑ k ∈ Finset.range (M_r + 1), β m k < (1 / 2 : ℝ) ^ (r + 2) :=
      hfin_zero.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨m, hm_gt, hm_small⟩ := ((eventually_gt_atTop p.1.1).and hev_small).exists
    let J : Finset ℕ := (N m).filter fun k ↦ M_r < k
    let J_le : Finset ℕ := (N m).filter fun k ↦ ¬ M_r < k
    have hpart : ∑ k ∈ J, β m k + ∑ k ∈ J_le, β m k = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hβ_sum_N m]
    have hJ_le_bound : ∑ k ∈ J_le, β m k ≤ ∑ k ∈ Finset.range (M_r + 1), β m k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ (hβ_Icc m k).1
      intro k hk
      have hnot : ¬ M_r < k := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hnot))
    have hJ_sum_gt : 1 - (1 / 2 : ℝ) ^ (r + 2) < ∑ k ∈ J, β m k := by linarith
    have hpow_le : (1 / 2 : ℝ) ^ (r + 2) ≤ 1 / 2 := by
      have h := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 1 ≤ r + 2)
      simpa using h
    have hJ_pos : 0 < ∑ k ∈ J, β m k := by linarith
    have hJ_ne : J.Nonempty := by
      by_contra hJe
      rw [Finset.not_nonempty_iff_eq_empty] at hJe
      simp [hJe] at hJ_pos
    have hord : M_r < J.min' hJ_ne := (Finset.mem_filter.mp (J.min'_mem hJ_ne)).2
    exact ⟨m, J, hJ_ne, hm_gt, Finset.filter_subset _ _, hord, hJ_sum_gt⟩
  choose nextM nextJ hnextJ_ne hnext_lt hnext_sub hnext_ord hnext_sum using hstep_block
  let blk : ℕ → {q : ℕ × Finset ℕ // q.2.Nonempty} :=
    Nat.rec ⟨(0, N 0), hN0_ne⟩ fun r pr ↦ ⟨(nextM r pr, nextJ r pr), hnextJ_ne r pr⟩
  let nSeq : ℕ → ℕ := fun r ↦ (blk r).1.1
  let I : ℕ → Finset ℕ := fun r ↦ (blk r).1.2
  have hI_ne : ∀ r, (I r).Nonempty := fun r ↦ (blk r).2
  have hnSeq_strict : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun r ↦ hnext_lt r (blk r)
  have hI_ord : ∀ r, (I r).max' (hI_ne r) < (I (r + 1)).min' (hI_ne (r + 1)) :=
    fun r ↦ hnext_ord r (blk r)
  have hI_sub : ∀ r, I r ⊆ N (nSeq r) := by
    intro r
    cases r with
    | zero => exact Subset.rfl
    | succ r => exact hnext_sub r (blk r)
  let Sblk : ℕ → ℝ := fun r ↦ ∑ k ∈ I r, β (nSeq r) k
  have hSblk_zero : Sblk 0 = 1 := hβ_sum_N 0
  have hSblk_le_one : ∀ r, Sblk r ≤ 1 := by
    intro r
    rw [← hβ_sum_N (nSeq r)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hI_sub r) fun k _ _ ↦ (hβ_Icc (nSeq r) k).1
  have h1_sub_Sblk : ∀ r, 1 - Sblk r ≤ (1 / 2 : ℝ) ^ (r + 1) := by
    intro r
    cases r with
    | zero =>
      rw [hSblk_zero]
      norm_num
    | succ r =>
      have hgt : 1 - (1 / 2 : ℝ) ^ (r + 2) < Sblk (r + 1) := hnext_sum r (blk r)
      linarith
  have hSblk_pos : ∀ r, 0 < Sblk r := by
    intro r
    have hpow_le : (1 / 2 : ℝ) ^ (r + 1) ≤ 1 / 2 := by
      have h := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le r))
      simpa using h
    linarith [h1_sub_Sblk r]
  let u : ℕ → StrongDual ℝ X := fun r ↦ ∑ k ∈ I r, (β (nSeq r) k / Sblk r) • x k
  have hu_cbc : IsConvexBlockSubsequence x u := by
    refine isConvexBlockSubsequence_of_blockWeights I hI_ne hI_ord
      (fun r k ↦ β (nSeq r) k / Sblk r) ?_ ?_ (fun _ ↦ rfl)
    · intro r k hk
      have h0 : 0 ≤ β (nSeq r) k := (hβ_Icc (nSeq r) k).1
      have hle : β (nSeq r) k ≤ Sblk r :=
        Finset.single_le_sum (fun j _ ↦ (hβ_Icc (nSeq r) j).1) hk
      exact ⟨div_nonneg h0 (hSblk_pos r).le, (div_le_one (hSblk_pos r)).mpr hle⟩
    · intro r
      rw [← Finset.sum_div]
      exact div_self (hSblk_pos r).ne'
  have hpert_norm : ∀ r, ‖z (nSeq r) - u r‖ ≤ (1 / 2 : ℝ) ^ r := by
    intro r
    have hdecomp_z : z (nSeq r) =
        ∑ k ∈ N (nSeq r) \ I r, β (nSeq r) k • x k + ∑ k ∈ I r, β (nSeq r) k • x k := by
      rw [hz_eq_β (nSeq r), ← Finset.sum_sdiff (hI_sub r)]
    have hrest_sum : ∑ k ∈ N (nSeq r) \ I r, β (nSeq r) k = 1 - Sblk r := by
      have h := Finset.sum_sdiff (hI_sub r) (f := β (nSeq r))
      rw [hβ_sum_N (nSeq r)] at h
      linarith
    have hu_scale : u r = (Sblk r)⁻¹ • ∑ k ∈ I r, β (nSeq r) k • x k := by
      dsimp only [u]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul]
    have hrew : z (nSeq r) - u r =
        ∑ k ∈ N (nSeq r) \ I r, β (nSeq r) k • x k -
          ((Sblk r)⁻¹ - 1) • ∑ k ∈ I r, β (nSeq r) k • x k := by
      rw [hdecomp_z, hu_scale]
      have hB : ((Sblk r)⁻¹ - 1) • ∑ k ∈ I r, β (nSeq r) k • x k =
          (Sblk r)⁻¹ • ∑ k ∈ I r, β (nSeq r) k • x k -
            ∑ k ∈ I r, β (nSeq r) k • x k := by
        refine eq_sub_iff_add_eq.mpr ?_
        calc
          ((Sblk r)⁻¹ - 1) • ∑ k ∈ I r, β (nSeq r) k • x k +
              ∑ k ∈ I r, β (nSeq r) k • x k =
            (((Sblk r)⁻¹ - 1) + 1) • ∑ k ∈ I r, β (nSeq r) k • x k := by
              rw [add_smul, one_smul]
          _ = (Sblk r)⁻¹ • ∑ k ∈ I r, β (nSeq r) k • x k := by rw [sub_add_cancel]
      rw [hB]
      abel
    have hinv_ge_one : 0 ≤ (Sblk r)⁻¹ - 1 :=
      sub_nonneg.mpr ((one_le_inv₀ (hSblk_pos r)).mpr (hSblk_le_one r))
    have hb_rest : ‖∑ k ∈ N (nSeq r) \ I r, β (nSeq r) k • x k‖ ≤ 1 - Sblk r := by
      rw [← hrest_sum]
      refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_of_nonneg (hβ_Icc (nSeq r) k).1]
    have hb_scale : ‖((Sblk r)⁻¹ - 1) • ∑ k ∈ I r, β (nSeq r) k • x k‖ ≤ 1 - Sblk r := by
      rw [norm_smul, Real.norm_of_nonneg hinv_ge_one]
      have hI_norm : ‖∑ k ∈ I r, β (nSeq r) k • x k‖ ≤ Sblk r := by
        refine (norm_sum_smul_le_sum_abs hx _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_of_nonneg (hβ_Icc (nSeq r) k).1]
      calc
        ((Sblk r)⁻¹ - 1) * ‖∑ k ∈ I r, β (nSeq r) k • x k‖ ≤
            ((Sblk r)⁻¹ - 1) * Sblk r := mul_le_mul_of_nonneg_left hI_norm hinv_ge_one
        _ = 1 - Sblk r := by rw [sub_mul, inv_mul_cancel₀ (hSblk_pos r).ne', one_mul]
    rw [hrew]
    have hpow_two : 2 * (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r := by ring
    refine (norm_sub_le _ _).trans ?_
    linarith [h1_sub_Sblk r]
  have hu_diff_zero : Tendsto (fun r ↦ u r - z (nSeq r)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
    rw [norm_sub_rev]
    exact hpert_norm r
  have hu_lim : Tendsto (fun r ↦ StrongDual.toWeakDual (u r)) atTop (𝓝 zLim) := by
    have hz_sub : Tendsto (fun r ↦ StrongDual.toWeakDual (z (nSeq r))) atTop (𝓝 zLim) :=
      hz_lim.comp hnSeq_strict.tendsto_atTop
    have hdiff_weak := tendsto_toWeakDual_zero_of_tendsto_zero hu_diff_zero
    have hsum := hz_sub.add hdiff_weak
    rw [add_zero] at hsum
    refine hsum.congr fun r ↦ ?_
    simp [map_sub]
  exact ⟨u, hu_cbc, hu_lim⟩

/-! ### Main theorem: Property `ℰ'` implies weak-star convex block compact dual ball -/

/-- Every real normed space (and in particular every Banach space) satisfying property `ℰ'` has a
weak-star convex block compact dual unit ball. -/
theorem hasWeakStarConvexBlockCompactDualBall_of_hasPropertyEPrime
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hE' : HasPropertyEPrime X) :
    HasWeakStarConvexBlockCompactDualBall X := by
  rw [hasWeakStarConvexBlockCompactDualBall_iff_norm_le_one]
  intro x hx
  let C : Set (StrongDual ℝ X) := convexHull ℝ (Set.range x)
  let Cw : Set (WeakDual ℝ X) := StrongDual.toWeakDual '' C
  by_cases hcase : seqClosure Cw = StrongDual.toWeakDual '' closure C
  · exact exists_subseq_tendsto_of_seqClosure_eq_normClosure hE' hx hcase
  · have hnot_sub : ¬ seqClosure Cw ⊆ StrongDual.toWeakDual '' closure C := fun hsub ↦
      hcase (Subset.antisymm hsub normClosure_subset_seqClosure_toWeakDual)
    obtain ⟨xStar, ⟨yw, hyw_Cw, hyw_lim⟩, hxStar_not_cl⟩ := Set.not_subset.mp hnot_sub
    choose y₀ hy₀_C hy₀_eq using fun n ↦ hyw_Cw n
    have hy₀_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (y₀ n)) atTop (𝓝 xStar) := by
      simpa only [hy₀_eq] using hyw_lim
    have hex_comb : ∀ n, ∃ (F : Finset ℕ) (lam : ℕ → ℝ),
        (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k ∉ F, lam k = 0) ∧
          ∑ k ∈ F, lam k = 1 ∧ y₀ n = ∑ k ∈ F, lam k • x k := by
      intro n
      have hmem : y₀ n ∈ convexHull ℝ (Set.range x) := hy₀_C n
      rw [convexHull_range_eq_exists_affineCombination] at hmem
      obtain ⟨F, w, hw0, hw1, hcomb⟩ := hmem
      rw [Finset.affineCombination_eq_linear_combination F x w hw1] at hcomb
      let lam : ℕ → ℝ := fun k ↦ if k ∈ F then w k else 0
      refine ⟨F, lam, ?_, fun k hk ↦ by simp [lam, hk], ?_, ?_⟩
      · intro k
        dsimp only [lam]
        split_ifs with hk
        · exact ⟨hw0 k hk, hw1 ▸ Finset.single_le_sum hw0 hk⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · rw [← hw1]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [lam, hk]
      · rw [← hcomb]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [lam, hk]
    choose F₀ lam₀ hlam₀_Icc hlam₀_zero hlam₀_sum hy₀_comb using hex_comb
    let lamCube : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) := fun n k ↦ ⟨lam₀ n k, hlam₀_Icc n k⟩
    obtain ⟨L_cube, φ₁, hφ₁, hφ₁_lim⟩ := SeqCompactSpace.tendsto_subseq lamCube
    let L : ℕ → ℝ := fun k ↦ (L_cube k).1
    have hL_Icc : ∀ k, L k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ (L_cube k).2
    have hlam₁_lim : ∀ k, Tendsto (fun n ↦ lam₀ (φ₁ n) k) atTop (𝓝 (L k)) := fun k ↦ by
      have hproj : Continuous (fun f : ℕ → Set.Icc (0 : ℝ) 1 ↦ (f k).1) :=
        continuous_subtype_val.comp (continuous_apply k)
      exact (hproj.tendsto L_cube).comp hφ₁_lim
    obtain ⟨φ₂, hφ₂, hφ₂_diag⟩ := exists_diagonal_eventually_monotone hlam₁_lim
    let ψ₁₂ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ₁₂ : StrictMono ψ₁₂ := hφ₁.comp hφ₂
    obtain ⟨hL_sum, hL_tsum_lt⟩ := summable_and_tsum_lt_one_of_not_mem_normClosure hx hxStar_not_cl
      (fun n ↦ hy₀_C (ψ₁₂ n)) (hy₀_lim.comp hψ₁₂.tendsto_atTop)
      (fun n k ↦ hlam₀_Icc (ψ₁₂ n) k) (fun n ↦ hlam₀_zero (ψ₁₂ n))
      (fun n ↦ hlam₀_sum (ψ₁₂ n)) (fun n ↦ hy₀_comb (ψ₁₂ n)) hL_Icc
      (fun k ↦ (hlam₁_lim k).comp hφ₂.tendsto_atTop)
    let lamSum : ℝ := ∑' k, L k
    have hgap_pos : 0 < 1 - lamSum := sub_pos.mpr hL_tsum_lt
    let N₁₂ : ℕ → Finset ℕ := fun n ↦ (F₀ (ψ₁₂ n)).filter fun k ↦ L k < lam₀ (ψ₁₂ n) k
    have hmem_N₁₂ : ∀ n k, k ∈ N₁₂ n ↔ L k < lam₀ (ψ₁₂ n) k := by
      intro n k
      simp only [N₁₂, Finset.mem_filter]
      refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨?_, hlt⟩⟩
      by_contra hkF
      linarith [hlam₀_zero (ψ₁₂ n) k hkF, (hL_Icc k).1]
    let s₁₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ N₁₂ n, (lam₀ (ψ₁₂ n) k - L k)
    have hs₁₂_Icc : ∀ n, s₁₂ n ∈ Set.Icc (1 - lamSum) 1 := by
      intro n
      have hN_sub : N₁₂ n ⊆ F₀ (ψ₁₂ n) := Finset.filter_subset _ _
      have hpart : ∑ k ∈ N₁₂ n, lam₀ (ψ₁₂ n) k + ∑ k ∈ F₀ (ψ₁₂ n) \ N₁₂ n, lam₀ (ψ₁₂ n) k = 1 := by
        rw [add_comm, Finset.sum_sdiff hN_sub, hlam₀_sum (ψ₁₂ n)]
      have hcompl_le : ∑ k ∈ F₀ (ψ₁₂ n) \ N₁₂ n, lam₀ (ψ₁₂ n) k ≤
          ∑ k ∈ F₀ (ψ₁₂ n) \ N₁₂ n, L k := Finset.sum_le_sum fun k hk ↦
        le_of_not_gt fun hlt ↦ (Finset.mem_sdiff.mp hk).2 ((hmem_N₁₂ n k).mpr hlt)
      have hF_le_tsum : ∑ k ∈ N₁₂ n, L k + ∑ k ∈ F₀ (ψ₁₂ n) \ N₁₂ n, L k ≤ lamSum := by
        rw [add_comm, Finset.sum_sdiff hN_sub]
        exact hL_sum.sum_le_tsum (F₀ (ψ₁₂ n)) fun k _ ↦ (hL_Icc k).1
      have hs_eq : s₁₂ n = ∑ k ∈ N₁₂ n, lam₀ (ψ₁₂ n) k - ∑ k ∈ N₁₂ n, L k :=
        Finset.sum_sub_distrib _ _
      exact ⟨by linarith, by
        linarith [Finset.sum_nonneg fun k (_ : k ∈ N₁₂ n) ↦ (hL_Icc k).1,
          Finset.sum_nonneg fun k (_ : k ∈ F₀ (ψ₁₂ n) \ N₁₂ n) ↦ (hlam₀_Icc (ψ₁₂ n) k).1]⟩
    obtain ⟨lam'_sub, φ₃, hφ₃, hφ₃_lim⟩ :=
      SeqCompactSpace.tendsto_subseq (fun n ↦ (⟨s₁₂ n, hs₁₂_Icc n⟩ : Set.Icc (1 - lamSum) 1))
    let ψ : ℕ → ℕ := ψ₁₂ ∘ φ₃
    have hψ : StrictMono ψ := hψ₁₂.comp hφ₃
    let F : ℕ → Finset ℕ := fun n ↦ F₀ (ψ n)
    let lam : ℕ → ℕ → ℝ := fun n k ↦ lam₀ (ψ n) k
    let N : ℕ → Finset ℕ := fun n ↦ N₁₂ (φ₃ n)
    let s : ℕ → ℝ := fun n ↦ s₁₂ (φ₃ n)
    have hlam_lim : ∀ k, Tendsto (fun n ↦ lam n k) atTop (𝓝 (L k)) := fun k ↦
      (hlam₁_lim k).comp (hφ₂.comp hφ₃).tendsto_atTop
    have hmem_N : ∀ n k, k ∈ N n ↔ L k < lam n k := fun n k ↦ hmem_N₁₂ (φ₃ n) k
    let M : Set ℕ := {k : ℕ | ∀ᶠ n in atTop, k ∈ N n}
    have hev_N_iff_M : ∀ k, ∀ᶠ n in atTop, (k ∈ N n ↔ k ∈ M) := by
      intro k
      rcases hφ₂_diag k with ⟨_, hgt_ev⟩ | ⟨_, hle_ev⟩
      · have hevN : ∀ᶠ n in atTop, k ∈ N n :=
          (hφ₃.tendsto_atTop.eventually hgt_ev).mono fun n hn ↦ (hmem_N n k).mpr hn
        exact hevN.mono fun n hn ↦ ⟨fun _ ↦ hevN, fun _ ↦ hn⟩
      · have hevNotN : ∀ᶠ n in atTop, k ∉ N n :=
          (hφ₃.tendsto_atTop.eventually hle_ev).mono fun n hn hkN ↦
            not_lt_of_ge hn ((hmem_N n k).mp hkN)
        have hkNotM : k ∉ M := by
          intro hkM
          rcases (hkM.and hevNotN).exists with ⟨_, hn1, hn2⟩
          exact hn2 hn1
        exact hevNotN.mono fun n hn ↦ ⟨fun hkN ↦ absurd hkN hn, fun hkM ↦ absurd hkM hkNotM⟩
    obtain ⟨yMinusLim, hyMinus_lim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_yMinus_of_eventually_const_mem hx (fun n k ↦ (hlam₀_Icc (ψ n) k).1)
        (fun n ↦ hlam₀_zero (ψ n)) (fun k ↦ (hL_Icc k).1) hL_sum hlam_lim hmem_N hev_N_iff_M)
    have hyPlus_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (∑ k ∈ N n, lam n k • x k)) atTop
        (𝓝 (xStar - StrongDual.toWeakDual yMinusLim)) := by
      have hw_minus : Tendsto
          (fun n ↦ StrongDual.toWeakDual (∑ k ∈ F n \ N n, lam n k • x k)) atTop
          (𝓝 (StrongDual.toWeakDual yMinusLim)) :=
        (NormedSpace.Dual.toWeakDual_continuous.tendsto yMinusLim).comp hyMinus_lim
      refine ((hy₀_lim.comp hψ.tendsto_atTop).sub hw_minus).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← map_sub]
      refine congr_arg _ (eq_sub_of_add_eq ?_).symm
      have hN_sub_F : N n ⊆ F n := Finset.filter_subset _ _
      rw [hy₀_comb (ψ n), ← Finset.sum_sdiff hN_sub_F, add_comm]
    obtain ⟨zLim, hz_lim⟩ := exists_tendsto_normalized_positive_part hx hL_Icc hL_sum hev_N_iff_M
      (hgap_pos.trans_le lam'_sub.2.1) ((continuous_subtype_val.tendsto lam'_sub).comp hφ₃_lim)
      hyPlus_lim
    let β : ℕ → ℕ → ℝ := fun n k ↦ if k ∈ N n then (lam n k - L k) / s n else 0
    have hs_Icc : ∀ n, s n ∈ Set.Icc (1 - lamSum) 1 := fun n ↦ hs₁₂_Icc (φ₃ n)
    have hs_pos : ∀ n, 0 < s n := fun n ↦ hgap_pos.trans_le (hs_Icc n).1
    have hβ_Icc : ∀ n k, β n k ∈ Set.Icc (0 : ℝ) 1 := by
      intro n k
      dsimp only [β]
      split_ifs with hkN
      · have hpos : 0 < lam n k - L k := sub_pos.mpr ((hmem_N n k).mp hkN)
        have hle : lam n k - L k ≤ s n := Finset.single_le_sum (f := fun j ↦ lam n j - L j)
          (fun j hj ↦ sub_nonneg.mpr ((hmem_N n j).mp hj).le) hkN
        exact ⟨div_nonneg hpos.le (hs_pos n).le, (div_le_one (hs_pos n)).mpr hle⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hβ_sum_N : ∀ n, ∑ k ∈ N n, β n k = 1 := fun n ↦ by
      rw [show ∑ k ∈ N n, β n k = (∑ k ∈ N n, (lam n k - L k)) / s n from by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk ↦ by simp [β, hk]]
      exact div_self (hs_pos n).ne'
    have hz_eq_β : ∀ n, (s n)⁻¹ • ∑ k ∈ N n, (lam n k - L k) • x k =
        ∑ k ∈ N n, β n k • x k := fun n ↦ by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [β, hk, smul_smul, div_eq_inv_mul]
    have hβ_zero : ∀ k, Tendsto (fun n ↦ β n k) atTop (𝓝 0) := fun k ↦ by
      have hupper : Tendsto (fun n ↦ |lam n k - L k| / (1 - lamSum)) atTop (𝓝 0) := by
        simpa using (((hlam_lim k).sub_const (L k)).abs).div_const (1 - lamSum)
      refine squeeze_zero (fun n ↦ (hβ_Icc n k).1) (fun n ↦ ?_) hupper
      dsimp only [β]
      split_ifs with hkN
      · have hpos : 0 < lam n k - L k := sub_pos.mpr ((hmem_N n k).mp hkN)
        rw [abs_of_pos hpos]
        exact div_le_div_of_nonneg_left hpos.le hgap_pos (hs_Icc n).1
      · positivity
    obtain ⟨u, hu_cbc, hu_lim⟩ := exists_convexBlockSubsequence_of_normalized_tendsto hx hz_lim
      hβ_Icc hβ_sum_N hz_eq_β hβ_zero
    exact ⟨u, zLim, hu_cbc, hu_lim⟩

end Papers.arxiv_2303_02122

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08411.WaveGeometry
public import Papers.arxiv_2308_08411.WaveSumCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave Equation Difference-Phase Lattice Counting Bound (Lemma 3.1(1))

Complete unconditional formalization of the wave difference-phase lattice counting estimate
(Lemma 3.1(1), `\label{counting:wave}`, `\eqref{counting:eq1}`) in dimensions $d \ge 3$ from
Section 3.1.2 of Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.08411».wave_counting_diff`: unconditional proof of Lemma 3.1(1)
  (`waveDiffCount d N a m ≤ C * (min A N)⁻¹ * N ^ d` for $d \ge 3$ and $A, N \ge 1$).

## Source correspondence

* Section 3.1.2, Lemma 3.1(1) (`\label{counting:wave}`, `\eqref{counting:eq1}`):
  `wave_counting_diff`.
-/

public section

namespace Papers.arxiv_2308_08411

/-! ### 1. Combinatorial and Directional Gradient Fiber Helpers -/

private lemma card_fiber_mul_bound_diff {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) {A M : ℝ} (hM : 0 ≤ M)
    (himg : ((T.image f).card : ℝ) ≤ A)
    (hfib : ∀ y ∈ T.image f, ((T.filter fun x ↦ f x = y).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ A * M := by
  rw [Finset.card_eq_sum_card_image f T, Nat.cast_sum]
  calc ∑ y ∈ T.image f, ((T.filter fun x ↦ f x = y).card : ℝ)
      ≤ ∑ _y ∈ T.image f, M := Finset.sum_le_sum hfib
    _ = ((T.image f).card : ℝ) * M := by simp
    _ ≤ A * M := mul_le_mul_of_nonneg_right himg hM

private lemma card_biUnion_bool_diff_le {d : ℕ} {α : Type*} [DecidableEq α]
    (T : Finset α) (B : Fin d → Bool → Finset α) {C : ℝ}
    (hcov : T ⊆ Finset.univ.biUnion fun i ↦ ({true, false} : Finset Bool).biUnion fun pos ↦ B i pos)
    (hbucket : ∀ i pos, ((B i pos).card : ℝ) ≤ C) :
    (T.card : ℝ) ≤ (2 * (d : ℝ)) * C := by
  have h1 : T.card ≤ ∑ i : Fin d, ∑ pos ∈ ({true, false} : Finset Bool), (B i pos).card :=
    (Finset.card_le_card hcov).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  have h2 : (T.card : ℝ) ≤
      ∑ i : Fin d, ∑ pos ∈ ({true, false} : Finset Bool), ((B i pos).card : ℝ) := by
    exact_mod_cast h1
  calc (T.card : ℝ)
      ≤ ∑ i : Fin d, ∑ pos ∈ ({true, false} : Finset Bool), ((B i pos).card : ℝ) := h2
    _ ≤ ∑ _i : Fin d, (2 * C) := Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.sum_pair (by decide)]; linarith [hbucket i true, hbucket i false]
    _ = (2 * (d : ℝ)) * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sum_subtype_ne_erase_diff {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (∑ j : {j : Fin d // j ≠ i}, f j.1) = ∑ j ∈ Finset.univ.erase i, f j :=
  Finset.sum_bij (fun (j : {j : Fin d // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_waveDiff_grad_bucket_bound {d : ℕ} (hd : 1 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    (a : Fin d → ℤ) (m : ℤ) {η : ℝ} (hη : 0 < η) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      η ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖) :
    ∃ B : Fin d → Bool → Finset (Fin d → ℤ),
      (T ⊆ Finset.univ.biUnion fun i ↦ ({true, false} : Finset Bool).biUnion fun pos ↦ B i pos) ∧
      (∀ i pos, B i pos ⊆ T) ∧
      (∀ i pos (y : {j : Fin d // j ≠ i} → ℤ),
        (((B i pos).filter fun n ↦ (fun j : {j : Fin d // j ≠ i} ↦ n j.1) = y).card : ℝ) ≤
          6 + 24 * Real.sqrt (d : ℝ) / η) := by
  classical
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  let grad : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n ↦
    ‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n
  let B : Fin d → Bool → Finset (Fin d → ℤ) := fun i pos ↦
    T.filter fun n ↦ η / Real.sqrt (d : ℝ) ≤ (if pos then (1 : ℝ) else -1) * (grad n).ofLp i
  refine ⟨B, ?_, fun i pos ↦ Finset.filter_subset _ _, fun i pos y ↦ ?_⟩
  · intro n hn
    obtain ⟨i, pos, hcoord⟩ := exists_coord_ge_norm_div_sqrt hd (grad n)
    have hgrad_ge : η / Real.sqrt (d : ℝ) ≤ (if pos then (1 : ℝ) else -1) * (grad n).ofLp i :=
      (div_le_div_of_nonneg_right (hT n hn).2.2.2 hd_pos.le).trans hcoord
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨i, pos, ?_, Finset.mem_filter.mpr ⟨hn, hgrad_ge⟩⟩
    cases pos <;> simp
  · let F := (B i pos).filter fun n ↦ (fun j : {j : Fin d // j ≠ i} ↦ n j.1) = y
    let M : ℕ := Nat.ceil (2 * N)
    let c : ℝ := (a i : ℝ)
    let ρ₀ : ℝ := Real.sqrt (∑ j : {j : Fin d // j ≠ i}, (y j : ℝ) ^ 2)
    let ρ₁ : ℝ := Real.sqrt (∑ j : {j : Fin d // j ≠ i}, ((a j.1 : ℝ) + (y j : ℝ)) ^ 2)
    let S_fib := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun t : ℤ ↦
      1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
      1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - (m : ℝ)| ≤ 2 ∧
      η / Real.sqrt (d : ℝ) ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
          (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))
    have hinj : Set.InjOn (fun n : Fin d → ℤ ↦ n i) F := fun n₁ hn₁ n₂ hn₂ hi_eq ↦ by
      ext j
      by_cases hji : j = i
      · subst hji; exact hi_eq
      · exact (congrFun (Finset.mem_filter.mp hn₁).2 ⟨j, hji⟩).trans
          (congrFun (Finset.mem_filter.mp hn₂).2 ⟨j, hji⟩).symm
    have himg : F.image (fun n : Fin d → ℤ ↦ n i) ⊆ S_fib := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, hnF, rfl⟩
      rcases Finset.mem_filter.mp hnF with ⟨hnB, hny⟩
      rcases Finset.mem_filter.mp hnB with ⟨hnT, hslope⟩
      obtain ⟨hn_shell, han1, hm2, _⟩ := hT n hnT
      have hn_cube : n i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn_shell).1 i
      have hnorm_n : ‖toEuclid n‖ = Real.sqrt ((n i : ℝ) ^ 2 + ρ₀ ^ 2) := by
        have hsq : ‖toEuclid n‖ ^ 2 = (n i : ℝ) ^ 2 + ρ₀ ^ 2 := by
          rw [norm_toEuclid_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (n j : ℝ) ^ 2) (Finset.mem_univ i),
            ← sum_subtype_ne_erase_diff]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hny j]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hnorm_an : ‖toEuclid (a + n)‖ = Real.sqrt (((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2) := by
        have hsq : ‖toEuclid (a + n)‖ ^ 2 = ((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2 := by
          rw [norm_toEuclid_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ ((a + n) j : ℝ) ^ 2)
              (Finset.mem_univ i), ← sum_subtype_ne_erase_diff]
          have h0 : ((a + n) i : ℝ) ^ 2 = ((n i : ℝ) + c) ^ 2 := by
            simp only [Pi.add_apply, Int.cast_add, c]; ring
          rw [h0]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjk : n j.1 = y j := congrFun hny j
          simp [Pi.add_apply, hjk]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hgrad_coord : (grad n).ofLp i =
          ((n i : ℝ) + c) / Real.sqrt (((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
            (n i : ℝ) / Real.sqrt ((n i : ℝ) ^ 2 + ρ₀ ^ 2) := by
        dsimp [grad, c]
        simp only [toEuclid_apply, Pi.add_apply, Int.cast_add, inv_mul_eq_div, hnorm_n, hnorm_an]
        ring
      have hn_half : 1 / 2 ≤ ‖toEuclid n‖ := by linarith [(mem_dyadicShell_iff.mp hn_shell).1]
      refine Finset.mem_filter.mpr ⟨hn_cube, ?_, ?_, ?_, ?_⟩
      · rwa [← hnorm_n]
      · rwa [← hnorm_an]
      · rwa [← hnorm_an, ← hnorm_n]
      · rwa [← hgrad_coord]
    have hcard_le : F.card ≤ S_fib.card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
    have hfib_le := card_waveDiff_fiber_le M c ρ₀ ρ₁ (m : ℝ) (η / Real.sqrt (d : ℝ))
      (by positivity) pos
    have hdiv_eq : 6 + 24 / (η / Real.sqrt (d : ℝ)) = 6 + 24 * Real.sqrt (d : ℝ) / η := by
      field_simp [hη.ne', hd_pos.ne']
    exact (Nat.cast_le.mpr hcard_le).trans (hfib_le.trans_eq hdiv_eq)

private lemma card_waveDiff_grad_unrestricted_le {d : ℕ} (hd : 1 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    (a : Fin d → ℤ) (m : ℤ) {η : ℝ} (hη : 0 < η) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      η ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖) :
    (T.card : ℝ) ≤
      (2 * (d : ℝ) * 7 ^ (d - 1) * (6 + 24 * Real.sqrt (d : ℝ) / η)) * N ^ (d - 1) := by
  classical
  obtain ⟨B, hcov, hsubT, hfib⟩ := card_waveDiff_grad_bucket_bound hd hN a m hη T hT
  let M : ℕ := Nat.ceil (2 * N)
  have hceil : (M : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hbase : ((2 * M + 1 : ℕ) : ℝ) ≤ 7 * N := by push_cast; linarith
  refine (card_biUnion_bool_diff_le (C := (7 * N) ^ (d - 1) * (6 + 24 * Real.sqrt (d : ℝ) / η))
    T B hcov fun i pos ↦ ?_).trans_eq (by rw [mul_pow]; ring)
  let proj : (Fin d → ℤ) → ({j : Fin d // j ≠ i} → ℤ) := fun n j ↦ n j.1
  refine card_fiber_mul_bound_diff (B i pos) proj (by positivity) ?_ fun y _ ↦ hfib i pos y
  let cube : Finset ({j : Fin d // j ≠ i} → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have himg : (B i pos).image proj ⊆ cube := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    exact Fintype.mem_piFinset.mpr fun j ↦
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hT n (hsubT i pos hn)).1).1 j.1
  have hcard_sub : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    simp [Fintype.card_subtype_compl]
  have hcube_card : cube.card = (2 * M + 1) ^ (d - 1) := by
    dsimp [cube]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_sub, Int.card_Icc]
    congr 1; omega
  calc (((B i pos).image proj).card : ℝ)
      ≤ (cube.card : ℝ) := by exact_mod_cast Finset.card_le_card himg
    _ = ((2 * M + 1 : ℕ) : ℝ) ^ (d - 1) := by exact_mod_cast hcube_card
    _ ≤ (7 * N) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hbase (d - 1)

private lemma card_waveDiff_bucket_cyl_le {d : ℕ} (hd : 2 ≤ d) {N R η : ℝ}
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hη : 0 < η)
    (a : Fin d → ℤ) (ha : toEuclid a ≠ 0) (m : ℤ) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      η ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ∧
      ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ≤ R) :
    (T.card : ℝ) ≤ (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
      N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η) := by
  classical
  obtain ⟨B, hcov, hsubT, hfib⟩ := card_waveDiff_grad_bucket_bound (by omega : 1 ≤ d) hN a m hη T
    fun n hn ↦ let h := hT n hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  let M : ℝ := 6 + 24 * Real.sqrt (d : ℝ) / η
  have hM : 0 ≤ M := by positivity
  exact (card_biUnion_bool_diff_le T B hcov fun i pos ↦
    card_cylinder_inter_fiber_le hd (toEuclid a) ha hN hR hM i (B i pos)
      (fun n hn ↦ (hT n (hsubT i pos hn)).1)
      (fun n hn ↦ (hT n (hsubT i pos hn)).2.2.2.2)
      (fun y ↦ hfib i pos y)).trans_eq (by dsimp [M]; ring)

/-! ### 2. Geometric Altitude and Gradient Identities in Terms of Δ(a, n) -/

private lemma waveDiff_delta_props {d : ℕ} {a n : Fin d → ℤ}
    (ha : 0 < ‖toEuclid a‖) (hn : 0 < ‖toEuclid n‖) :
    let Δ := ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|
    0 ≤ Δ ∧
    Δ * ‖toEuclid a‖ ≤ ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 ∧
    ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤
      2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖) * Δ := by
  intro Δ
  have htri : |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ ‖toEuclid a‖ := by
    have heq : toEuclid (a + n) - toEuclid n = toEuclid a := by
      ext i; simp [toEuclid_apply, Pi.add_apply]
    simpa [heq] using abs_norm_sub_norm_le (toEuclid (a + n)) (toEuclid n)
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr htri
  have hsq : Δ * ‖toEuclid a‖ ≤ ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 := by
    have hid : ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 =
        Δ * (‖toEuclid a‖ + |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) := by
      dsimp [Δ]; rw [← sq_abs (‖toEuclid (a + n)‖ - ‖toEuclid n‖)]; ring
    rw [hid]
    nlinarith [abs_nonneg (‖toEuclid (a + n)‖ - ‖toEuclid n‖)]
  exact ⟨hΔ0, hsq, waveDiff_perp_le ha hn⟩

/-! ### 3. Case 1 (8 N ≤ A) and Case 2 (A < 8 N) Interval Bounds -/

private noncomputable def diffC1 (d : ℕ) : ℝ :=
  2 * 3 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d +
  2 * (d : ℝ) * 7 ^ (d - 1) * (6 + 48 * Real.sqrt (d : ℝ)) +
  2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
    6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3

private noncomputable def diffC2 (d : ℕ) : ℝ :=
  2 * 7 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d +
  2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
    16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72

private lemma card_waveDiff_case1_le {d : ℕ} (hd : 3 ≤ d) {A N L₀ : ℝ}
    (hN : 1 ≤ N) (hAN : 8 * N ≤ A)
    {a : Fin d → ℤ} (ha_lo : A / 2 ≤ ‖toEuclid a‖) (m : ℤ) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      L₀ ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ L₀ + 4) :
    (T.card : ℝ) ≤ diffC1 d * N ^ (d - 1) := by
  classical
  have ha_pos : 0 < ‖toEuclid a‖ := by linarith
  have ha_ge4N : 4 * N ≤ ‖toEuclid a‖ := by linarith
  let Δ : (Fin d → ℤ) → ℝ := fun n ↦ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|
  let T_low := T.filter fun n ↦ Δ n ≤ 1
  let T_high := T.filter fun n ↦ 1 < Δ n
  have hsplit : (T.card : ℝ) ≤ (T_low.card : ℝ) + (T_high.card : ℝ) := by
    have hsub : T ⊆ T_low ∪ T_high := fun n hn ↦ by
      simp only [T_low, T_high, Finset.mem_union, Finset.mem_filter]
      rcases le_or_gt (Δ n) 1 with h | h <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le T_low T_high)
  have hgeom : ∀ n ∈ T,
      (∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ 6 * N * Δ n) ∧
      Δ n / (3 * N) ≤
        ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
    intro n hn
    obtain ⟨hn_shell, han1, _, _, _⟩ := hT n hn
    obtain ⟨hn1, hn2⟩ := mem_dyadicShell_iff.mp hn_shell
    have hn_pos : 0 < ‖toEuclid n‖ := by linarith
    obtain ⟨hΔ0, hsq, t, ht⟩ := waveDiff_delta_props ha_pos hn_pos
    have hratio : ‖toEuclid n‖ / ‖toEuclid a‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ ha_pos]; linarith
    have hperp : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ 6 * N * Δ n := by
      have h1 : 2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖) ≤ 6 * N := by nlinarith
      exact ht.trans (mul_le_mul_of_nonneg_right h1 hΔ0)
    have han_le : ‖toEuclid (a + n)‖ ≤ (3 / 2) * ‖toEuclid a‖ := by
      have htri : ‖toEuclid (a + n)‖ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := by
        have heq : toEuclid (a + n) = toEuclid a + toEuclid n := by
          ext i; simp [toEuclid_apply, Pi.add_apply]
        rw [heq]; exact norm_add_le _ _
      linarith
    have hgrad : Δ n / (3 * N) ≤
        ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
      rw [waveDiff_grad_eq hn_pos (by linarith)]
      have hden : ‖toEuclid n‖ * ‖toEuclid (a + n)‖ ≤ 3 * N * ‖toEuclid a‖ := by nlinarith
      calc Δ n / (3 * N)
          = (Δ n * ‖toEuclid a‖) / (3 * N * ‖toEuclid a‖) := by
              field_simp [ha_pos.ne', show N ≠ 0 by linarith]
        _ ≤ (‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2) /
              (‖toEuclid n‖ * ‖toEuclid (a + n)‖) :=
              div_le_div₀ ((mul_nonneg hΔ0 ha_pos.le).trans hsq) hsq (by positivity) hden
    exact ⟨⟨t, hperp⟩, hgrad⟩
  have hlow_card : (T_low.card : ℝ) ≤ (2 * 3 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * N ^ (d - 1) := by
    let cyl := (latticeCube d (Nat.ceil (2 * N))).filter fun n ↦
      ‖toEuclid n‖ ≤ 2 * N ∧ ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ≤ 3 * Real.sqrt N
    have hsub : T_low ⊆ cyl := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnT, hΔ1⟩
      obtain ⟨hn_shell, _, _, _, _⟩ := hT n hnT
      obtain ⟨t, ht⟩ := (hgeom n hnT).1
      have htsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ (3 * Real.sqrt N) ^ 2 := by
        have hsq : (3 * Real.sqrt N) ^ 2 = 9 * N := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        nlinarith
      have htnorm : ‖toEuclid n - t • toEuclid a‖ ≤ 3 * Real.sqrt N := by
        nlinarith [norm_nonneg (toEuclid n - t • toEuclid a), Real.sqrt_nonneg N]
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn_shell).1, (mem_dyadicShell_iff.mp hn_shell).2, t, htnorm⟩
    have hsqrt1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
    have hcyl := card_lattice_cylinder_le (by omega : 1 ≤ d) (toEuclid a)
      (L := 2 * N) (R := 3 * Real.sqrt N) (by linarith) (by linarith)
    have hd_split : d - 1 = 2 + (d - 3) := by omega
    have hsqrtN_le : Real.sqrt N ≤ N := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ N), Real.sqrt_nonneg N]
    have hpowN : N * (Real.sqrt N) ^ (d - 1) ≤ N ^ (d - 1) := by
      have h1 : (Real.sqrt N) ^ (d - 3) ≤ N ^ (d - 3) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg N) hsqrtN_le (d - 3)
      calc N * (Real.sqrt N) ^ (d - 1)
          = N * (Real.sqrt N) ^ (2 + (d - 3)) := by rw [hd_split]
        _ = N * (N * (Real.sqrt N) ^ (d - 3)) := by rw [pow_add, Real.sq_sqrt (by linarith)]
        _ ≤ N * (N * N ^ (d - 3)) := by gcongr
        _ = N ^ (2 + (d - 3)) := by rw [pow_add]; ring
        _ = N ^ (d - 1) := by rw [← hd_split]
    calc (T_low.card : ℝ)
        ≤ (cyl.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * (min (2 * N) (3 * Real.sqrt N)) ^ (d - 1) := hcyl
      _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * (3 * Real.sqrt N) ^ (d - 1) := by
            gcongr; exact min_le_right _ _
      _ = (2 * 3 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * (N * (Real.sqrt N) ^ (d - 1)) := by
            rw [mul_pow]; ring
      _ ≤ (2 * 3 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * N ^ (d - 1) := by gcongr
  have hhigh_card : (T_high.card : ℝ) ≤
      (2 * (d : ℝ) * 7 ^ (d - 1) * (6 + 48 * Real.sqrt (d : ℝ)) +
        2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
          6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3) *
        N ^ (d - 1) := by
    let Δ₁ : ℝ := max 1 L₀
    have hΔ₁_ge1 : 1 ≤ Δ₁ := le_max_left _ _
    have hΔ_range : ∀ n ∈ T_high, Δ₁ ≤ Δ n ∧ Δ n ≤ 5 * Δ₁ := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnT, hΔgt⟩
      obtain ⟨_, _, _, hL, hU⟩ := hT n hnT
      have hL_le : L₀ ≤ Δ₁ := le_max_right _ _
      exact ⟨max_le hΔgt.le hL, by linarith⟩
    by_cases hΔ_big : 2 * N < Δ₁
    · have h1 := card_waveDiff_grad_unrestricted_le (by omega : 1 ≤ d) hN a m
        (η := 1 / 2) (by norm_num) T_high fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnT, _⟩
          obtain ⟨hn_shell, han1, hm2, _, _⟩ := hT n hnT
          have hgsq : (1 / 2 : ℝ) ^ 2 ≤
              ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
            have h1 : (1 / 2 : ℝ) ^ 2 ≤ Δ₁ / (3 * N) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            exact h1.trans ((div_le_div_of_nonneg_right (hΔ_range n hn).1 (by positivity)).trans
              (hgeom n hnT).2)
          have hg_ge : 1 / 2 ≤
              ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ := by
            nlinarith [norm_nonneg (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) -
              ‖toEuclid n‖⁻¹ • toEuclid n)]
          exact ⟨hn_shell, han1, hm2, hg_ge⟩
      have heq : 6 + 24 * Real.sqrt (d : ℝ) / (1 / 2) = 6 + 48 * Real.sqrt (d : ℝ) := by ring
      rw [heq] at h1
      have hpos2 : 0 ≤ 2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
          6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3 := by
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push Not at hΔ_big
      let R : ℝ := 6 * Real.sqrt (N * Δ₁)
      let η : ℝ := Real.sqrt (Δ₁ / (3 * N))
      have hR_ge1 : 1 ≤ R := by
        have h1 : 1 ≤ Real.sqrt (N * Δ₁) := Real.one_le_sqrt.mpr (by nlinarith)
        dsimp [R]; linarith
      have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
      have ha_ne : toEuclid a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha_pos; linarith
      have hbuck := card_waveDiff_bucket_cyl_le (by omega : 2 ≤ d) hN hR_ge1 hη_pos a ha_ne m
        T_high fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnT, _⟩
          obtain ⟨hn_shell, han1, hm2, _, _⟩ := hT n hnT
          obtain ⟨⟨t, ht⟩, hgr⟩ := hgeom n hnT
          have hg_ge : η ≤
              ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ := by
            have h1 := Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right
              (hΔ_range n hn).1 (by positivity)).trans hgr)
            rwa [Real.sqrt_sq (norm_nonneg _)] at h1
          have htsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ R ^ 2 := by
            have h1 : 6 * N * Δ n ≤ 6 * N * (5 * Δ₁) :=
              mul_le_mul_of_nonneg_left (hΔ_range n hn).2 (by positivity)
            have hRsq : R ^ 2 = 36 * (N * Δ₁) := by
              dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
            nlinarith
          have htnorm : ‖toEuclid n - t • toEuclid a‖ ≤ R := by
            nlinarith [norm_nonneg (toEuclid n - t • toEuclid a)]
          exact ⟨hn_shell, han1, hm2, hg_ge, t, htnorm⟩
      have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
      have hη_eq : η = Real.sqrt Δ₁ / Real.sqrt (3 * N) := Real.sqrt_div (by positivity) (3 * N)
      have hM_le : 6 + 24 * Real.sqrt (d : ℝ) / η ≤
          (30 * Real.sqrt (d : ℝ)) * (Real.sqrt (3 * N) / Real.sqrt Δ₁) := by
        have hratio_ge1 : 1 ≤ Real.sqrt (3 * N) / Real.sqrt Δ₁ :=
          (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt (by linarith))
        have heq : 24 * Real.sqrt (d : ℝ) / η =
            (24 * Real.sqrt (d : ℝ)) * (Real.sqrt (3 * N) / Real.sqrt Δ₁) := by
          rw [hη_eq]; field_simp [show Real.sqrt Δ₁ ≠ 0 by positivity,
            show Real.sqrt (3 * N) ≠ 0 by positivity]
        rw [heq]; nlinarith
      have hsqrt_prod : Real.sqrt (N * Δ₁) * (Real.sqrt (3 * N) / Real.sqrt Δ₁) =
          Real.sqrt 3 * N := by
        rw [Real.sqrt_mul (by positivity) Δ₁, Real.sqrt_mul (by norm_num) N]
        have hΔ_ne : Real.sqrt Δ₁ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hNsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
        calc Real.sqrt N * Real.sqrt Δ₁ * (Real.sqrt 3 * Real.sqrt N / Real.sqrt Δ₁)
            = Real.sqrt 3 * (Real.sqrt N * Real.sqrt N) * (Real.sqrt Δ₁ / Real.sqrt Δ₁) := by ring
          _ = Real.sqrt 3 * N := by rw [hNsq, div_self hΔ_ne, mul_one]
      have hsqrt_le : Real.sqrt (N * Δ₁) ≤ Real.sqrt 2 * N := by
        have h1 : N * Δ₁ ≤ (Real.sqrt 2 * N) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hd2 : d - 2 = 1 + (d - 3) := by omega
      have hd1 : 1 + (1 + (d - 3)) = d - 1 := by omega
      have hR_pow : R ^ (d - 2) =
          6 ^ (d - 2) * (Real.sqrt (N * Δ₁) * (Real.sqrt (N * Δ₁)) ^ (d - 3)) := by
        dsimp [R]; rw [mul_pow]; congr 1; rw [hd2, pow_add, pow_one]
      have hpow_le : (Real.sqrt (N * Δ₁)) ^ (d - 3) ≤ (Real.sqrt 2) ^ (d - 3) * N ^ (d - 3) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le (d - 3)
      have hcomb : N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η) ≤
          6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3 *
            N ^ (d - 1) := by
        calc N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)
            ≤ N * (6 ^ (d - 2) * (Real.sqrt (N * Δ₁) * (Real.sqrt (N * Δ₁)) ^ (d - 3))) *
                ((30 * Real.sqrt (d : ℝ)) * (Real.sqrt (3 * N) / Real.sqrt Δ₁)) := by
              rw [← hR_pow]; gcongr
          _ = 6 ^ (d - 2) * (Real.sqrt (N * Δ₁)) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) *
                (Real.sqrt (N * Δ₁) * (Real.sqrt (3 * N) / Real.sqrt Δ₁)) * N := by ring
          _ ≤ 6 ^ (d - 2) * ((Real.sqrt 2) ^ (d - 3) * N ^ (d - 3)) * (30 * Real.sqrt (d : ℝ)) *
                (Real.sqrt 3 * N) * N := by rw [hsqrt_prod]; gcongr
          _ = 6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3 *
                (N * (N * N ^ (d - 3))) := by ring
          _ = 6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3 *
                N ^ (d - 1) := by
              rw [show N * (N * N ^ (d - 3)) = N ^ (d - 1) by
                calc N * (N * N ^ (d - 3)) = N ^ (1 + (1 + (d - 3))) := by ring
                  _ = N ^ (d - 1) := by rw [hd1]]
      have hpos1 : 0 ≤ 2 * (d : ℝ) * 7 ^ (d - 1) * (6 + 48 * Real.sqrt (d : ℝ)) * N ^ (d - 1) := by
        positivity
      calc (T_high.card : ℝ)
          ≤ (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)) := by
            linarith [show (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N *
              R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η) =
              (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)) by ring]
        _ ≤ (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3 *
                N ^ (d - 1)) := by gcongr
        _ ≤ (2 * (d : ℝ) * 7 ^ (d - 1) * (6 + 48 * Real.sqrt (d : ℝ)) +
              2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
                6 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * (30 * Real.sqrt (d : ℝ)) * Real.sqrt 3) *
              N ^ (d - 1) := by linarith
  dsimp [diffC1]
  linarith

private lemma card_waveDiff_case2_le {d : ℕ} (hd : 3 ≤ d) {A N L₀ : ℝ}
    (hA : 1 ≤ A) (hN : 1 ≤ N) (hAN : A < 8 * N)
    {a : Fin d → ℤ} (ha_lo : A / 2 ≤ ‖toEuclid a‖) (ha_hi : ‖toEuclid a‖ ≤ 2 * A)
    (m : ℤ) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      L₀ ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ L₀ + 4) :
    (T.card : ℝ) ≤ diffC2 d * (A⁻¹ * N ^ d) := by
  classical
  have ha_pos : 0 < ‖toEuclid a‖ := by linarith
  let Δ : (Fin d → ℤ) → ℝ := fun n ↦ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|
  let T_low := T.filter fun n ↦ Δ n ≤ 1
  let T_high := T.filter fun n ↦ 1 < Δ n
  have hsplit : (T.card : ℝ) ≤ (T_low.card : ℝ) + (T_high.card : ℝ) := by
    have hsub : T ⊆ T_low ∪ T_high := fun n hn ↦ by
      simp only [T_low, T_high, Finset.mem_union, Finset.mem_filter]
      rcases le_or_gt (Δ n) 1 with h | h <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le T_low T_high)
  have hgeom : ∀ n ∈ T,
      (∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ 48 * N ^ 2 / A * Δ n) ∧
      (A * Δ n) / (72 * N ^ 2) ≤
        ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
    intro n hn
    obtain ⟨hn_shell, han1, _, _, _⟩ := hT n hn
    obtain ⟨hn1, hn2⟩ := mem_dyadicShell_iff.mp hn_shell
    have hn_pos : 0 < ‖toEuclid n‖ := by linarith
    obtain ⟨hΔ0, hsq, t, ht⟩ := waveDiff_delta_props ha_pos hn_pos
    have hratio : ‖toEuclid n‖ / ‖toEuclid a‖ ≤ 4 * N / A := by
      rw [div_le_div_iff₀ ha_pos (by linarith)]; nlinarith
    have h1ratio : 1 + ‖toEuclid n‖ / ‖toEuclid a‖ ≤ 12 * N / A := by
      have h1 : 1 ≤ 8 * N / A := (one_le_div (by linarith)).mpr hAN.le
      have heq : 8 * N / A + 4 * N / A = 12 * N / A := by ring
      linarith
    have hperp : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ 48 * N ^ 2 / A * Δ n := by
      have h1 : 2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖) ≤ 48 * N ^ 2 / A := by
        calc 2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖)
            ≤ 2 * (2 * N) * (12 * N / A) := by gcongr
          _ = 48 * N ^ 2 / A := by ring
      exact ht.trans (mul_le_mul_of_nonneg_right h1 hΔ0)
    have han_le : ‖toEuclid (a + n)‖ ≤ 18 * N := by
      have htri : ‖toEuclid (a + n)‖ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := by
        have heq : toEuclid (a + n) = toEuclid a + toEuclid n := by
          ext i; simp [toEuclid_apply, Pi.add_apply]
        rw [heq]; exact norm_add_le _ _
      linarith
    have hgrad : (A * Δ n) / (72 * N ^ 2) ≤
        ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
      rw [waveDiff_grad_eq hn_pos (by linarith)]
      have hnum : (A * Δ n) / 2 ≤ ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 := by
        nlinarith
      have hden : ‖toEuclid n‖ * ‖toEuclid (a + n)‖ ≤ 36 * N ^ 2 := by nlinarith
      calc (A * Δ n) / (72 * N ^ 2)
          = ((A * Δ n) / 2) / (36 * N ^ 2) := by ring
        _ ≤ (‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2) /
              (‖toEuclid n‖ * ‖toEuclid (a + n)‖) :=
              div_le_div₀ ((mul_nonneg hΔ0 ha_pos.le).trans hsq) hnum (by positivity) hden
    exact ⟨⟨t, hperp⟩, hgrad⟩
  have hlow_card : (T_low.card : ℝ) ≤
      (2 * 7 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * (A⁻¹ * N ^ d) := by
    let R : ℝ := 7 * N / Real.sqrt A
    have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
    have hR_ge1 : 1 ≤ R := by
      rw [one_le_div hsqrtA_pos]
      have h1 : A ≤ (7 * N) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    let cyl := (latticeCube d (Nat.ceil (2 * N))).filter fun n ↦
      ‖toEuclid n‖ ≤ 2 * N ∧ ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ≤ R
    have hsub : T_low ⊆ cyl := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnT, hΔ1⟩
      obtain ⟨hn_shell, _, _, _, _⟩ := hT n hnT
      obtain ⟨t, ht⟩ := (hgeom n hnT).1
      have htsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ R ^ 2 := by
        have hRsq : R ^ 2 = 49 * N ^ 2 / A := by
          dsimp [R]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
        have h1 : 48 * N ^ 2 / A * Δ n ≤ 48 * N ^ 2 / A * 1 :=
          mul_le_mul_of_nonneg_left hΔ1 (by positivity)
        have h2 : 48 * N ^ 2 / A ≤ 49 * N ^ 2 / A :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        linarith
      have htnorm : ‖toEuclid n - t • toEuclid a‖ ≤ R := by
        nlinarith [norm_nonneg (toEuclid n - t • toEuclid a), show 0 ≤ R by positivity]
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn_shell).1, (mem_dyadicShell_iff.mp hn_shell).2, t, htnorm⟩
    have hcyl := card_lattice_cylinder_le (by omega : 1 ≤ d) (toEuclid a)
      (L := 2 * N) (R := R) (by linarith) hR_ge1
    have hsqrtA_ge1 : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr hA
    have hquot_le : N / Real.sqrt A ≤ N := div_le_self (by positivity) hsqrtA_ge1
    have hd_split : d - 1 = 2 + (d - 3) := by omega
    have hd_full : 1 + (2 + (d - 3)) = d := by omega
    have hpowNA : N * (N / Real.sqrt A) ^ (d - 1) ≤ A⁻¹ * N ^ d := by
      have h1 : (N / Real.sqrt A) ^ (d - 3) ≤ N ^ (d - 3) :=
        pow_le_pow_left₀ (by positivity) hquot_le (d - 3)
      have hsq : (N / Real.sqrt A) ^ 2 = N ^ 2 / A := by
        rw [div_pow, Real.sq_sqrt (by linarith)]
      calc N * (N / Real.sqrt A) ^ (d - 1)
          = N * ((N / Real.sqrt A) ^ 2 * (N / Real.sqrt A) ^ (d - 3)) := by
              rw [hd_split, pow_add]
        _ ≤ N * ((N ^ 2 / A) * N ^ (d - 3)) := by rw [hsq]; gcongr
        _ = A⁻¹ * (N * (N ^ 2 * N ^ (d - 3))) := by ring
        _ = A⁻¹ * N ^ d := by
              rw [show N * (N ^ 2 * N ^ (d - 3)) = N ^ d by
                calc N * (N ^ 2 * N ^ (d - 3)) = N ^ (1 + (2 + (d - 3))) := by ring
                  _ = N ^ d := by rw [hd_full]]
    calc (T_low.card : ℝ)
        ≤ (cyl.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * (min (2 * N) R) ^ (d - 1) := hcyl
      _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * R ^ (d - 1) := by gcongr; exact min_le_right _ _
      _ = (2 * 7 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * (N * (N / Real.sqrt A) ^ (d - 1)) := by
            dsimp [R]; rw [mul_div_assoc, mul_pow]; ring
      _ ≤ (2 * 7 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * (A⁻¹ * N ^ d) := by gcongr
  have hhigh_card : (T_high.card : ℝ) ≤
      (2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
        16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72) *
        (A⁻¹ * N ^ d) := by
    by_cases hemp : T_high = ∅
    · simp only [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Δ₁ : ℝ := max 1 L₀
      have hΔ₁_ge1 : 1 ≤ Δ₁ := le_max_left _ _
      have hΔ₁_le2A : Δ₁ ≤ 2 * A := by
        obtain ⟨_, _, _, hL₀, _⟩ := hT n₀ (Finset.mem_filter.mp hn₀).1
        have hΔ_le : Δ n₀ ≤ 2 * A := by
          dsimp [Δ]; linarith [abs_nonneg (‖toEuclid (a + n₀)‖ - ‖toEuclid n₀‖)]
        exact max_le (by linarith) (hL₀.trans hΔ_le)
      have hΔ_range : ∀ n ∈ T_high, Δ₁ ≤ Δ n ∧ Δ n ≤ 5 * Δ₁ := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnT, hΔgt⟩
        obtain ⟨_, _, _, hL, hU⟩ := hT n hnT
        have hL_le : L₀ ≤ Δ₁ := le_max_right _ _
        exact ⟨max_le hΔgt.le hL, by linarith⟩
      let R : ℝ := 16 * N * Real.sqrt (Δ₁ / A)
      let η : ℝ := Real.sqrt ((A * Δ₁) / (72 * N ^ 2))
      have hR_ge1 : 1 ≤ R := by
        have h1 : 1 ≤ 256 * N ^ 2 * (Δ₁ / A) := by
          rw [← mul_div_assoc, one_le_div (by linarith)]; nlinarith
        have h2 : 1 ≤ Real.sqrt (256 * N ^ 2 * (Δ₁ / A)) := Real.one_le_sqrt.mpr h1
        have heq : Real.sqrt (256 * N ^ 2 * (Δ₁ / A)) = R := by
          have h256 : (256 : ℝ) * N ^ 2 = (16 * N) ^ 2 := by ring
          rw [h256, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        linarith
      have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
      have ha_ne : toEuclid a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha_pos; linarith
      have hbuck := card_waveDiff_bucket_cyl_le (by omega : 2 ≤ d) hN hR_ge1 hη_pos a ha_ne m
        T_high fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnT, _⟩
          obtain ⟨hn_shell, han1, hm2, _, _⟩ := hT n hnT
          obtain ⟨⟨t, ht⟩, hgr⟩ := hgeom n hnT
          have hg_ge : η ≤
              ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ := by
            have h1 := Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΔ_range n hn).1 (by linarith))
              (by positivity)).trans hgr)
            rwa [Real.sqrt_sq (norm_nonneg _)] at h1
          have htsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ R ^ 2 := by
            have h1 : 48 * N ^ 2 / A * Δ n ≤ 48 * N ^ 2 / A * (5 * Δ₁) :=
              mul_le_mul_of_nonneg_left (hΔ_range n hn).2 (by positivity)
            have hRsq : R ^ 2 = 256 * N ^ 2 * (Δ₁ / A) := by
              dsimp [R]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
            have h2 : 48 * N ^ 2 / A * (5 * Δ₁) = 240 * N ^ 2 * (Δ₁ / A) := by ring
            have h3 : 240 * N ^ 2 * (Δ₁ / A) ≤ 256 * N ^ 2 * (Δ₁ / A) := by gcongr; norm_num
            linarith
          have htnorm : ‖toEuclid n - t • toEuclid a‖ ≤ R := by
            nlinarith [norm_nonneg (toEuclid n - t • toEuclid a)]
          exact ⟨hn_shell, han1, hm2, hg_ge, t, htnorm⟩
      have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
      have hη_le2 : η ≤ 2 := by
        have h1 : (A * Δ₁) / (72 * N ^ 2) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact (Real.sqrt_le_sqrt h1).trans_eq
          (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hM_le : 6 + 24 * Real.sqrt (d : ℝ) / η ≤
          48 * Real.sqrt (d : ℝ) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁)) := by
        have h6 : 6 ≤ 24 * Real.sqrt (d : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith
        have hη_eq : η = Real.sqrt A * Real.sqrt Δ₁ / (Real.sqrt 72 * N) := by
          dsimp [η]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by linarith),
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
        have hdiv : 24 * Real.sqrt (d : ℝ) / η =
            24 * Real.sqrt (d : ℝ) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁)) := by
          rw [hη_eq]; field_simp [show Real.sqrt A ≠ 0 by positivity,
            show Real.sqrt Δ₁ ≠ 0 by positivity, show N ≠ 0 by linarith]
        linarith
      have hsqrt_prod : Real.sqrt (Δ₁ / A) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁)) =
          Real.sqrt 72 * N / A := by
        rw [Real.sqrt_div (by positivity) A]
        have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hΔ_ne : Real.sqrt Δ₁ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hAsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (by linarith)
        calc (Real.sqrt Δ₁ / Real.sqrt A) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁))
            = (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt A)) * (Real.sqrt Δ₁ / Real.sqrt Δ₁) := by
                ring
          _ = Real.sqrt 72 * N / A := by rw [hAsq, div_self hΔ_ne, mul_one]
      have hratio_le : Real.sqrt (Δ₁ / A) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith)).mpr (by linarith))
      have hd2 : d - 2 = 1 + (d - 3) := by omega
      have hd_full : 1 + (d - 2) + 1 = d := by omega
      have hR_pow : R ^ (d - 2) =
          16 ^ (d - 2) * N ^ (d - 2) * (Real.sqrt (Δ₁ / A) * (Real.sqrt (Δ₁ / A)) ^ (d - 3)) := by
        dsimp [R]; rw [mul_pow, mul_pow]; congr 1; rw [hd2, pow_add, pow_one]
      have hcomb : N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η) ≤
          16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72 *
            (A⁻¹ * N ^ d) := by
        have hpow_le : (Real.sqrt (Δ₁ / A)) ^ (d - 3) ≤ (Real.sqrt 2) ^ (d - 3) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hratio_le (d - 3)
        calc N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)
            ≤ N * (16 ^ (d - 2) * N ^ (d - 2) *
                (Real.sqrt (Δ₁ / A) * (Real.sqrt (Δ₁ / A)) ^ (d - 3))) *
                (48 * Real.sqrt (d : ℝ) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁))) := by
              rw [← hR_pow]; gcongr
          _ = 16 ^ (d - 2) * (Real.sqrt (Δ₁ / A)) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) *
                (Real.sqrt (Δ₁ / A) * (Real.sqrt 72 * N / (Real.sqrt A * Real.sqrt Δ₁))) *
                (N * N ^ (d - 2)) := by ring
          _ ≤ 16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) *
                (Real.sqrt 72 * N / A) * (N * N ^ (d - 2)) := by
              rw [hsqrt_prod]; gcongr
          _ = 16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72 *
                (A⁻¹ * (N * N ^ (d - 2) * N)) := by ring
          _ = 16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72 *
                (A⁻¹ * N ^ d) := by
              rw [show N * N ^ (d - 2) * N = N ^ d by
                calc N * N ^ (d - 2) * N = N ^ (1 + (d - 2) + 1) := by ring
                  _ = N ^ d := by rw [hd_full]]
      calc (T_high.card : ℝ)
          ≤ (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)) := by
            linarith [show (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N *
              R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η) =
              (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (N * R ^ (d - 2) * (6 + 24 * Real.sqrt (d : ℝ) / η)) by ring]
        _ ≤ (2 * (d : ℝ)) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              (16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72 *
                (A⁻¹ * N ^ d)) := by gcongr
        _ = (2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 3) * 48 * Real.sqrt (d : ℝ) * Real.sqrt 72) *
              (A⁻¹ * N ^ d) := by ring
  dsimp [diffC2]
  linarith

private lemma card_waveDiff_interval_le {d : ℕ} (hd : 3 ≤ d) {A N L₀ : ℝ}
    (hA : 1 ≤ A) (hN : 1 ≤ N)
    {a : Fin d → ℤ} (ha_lo : A / 2 ≤ ‖toEuclid a‖) (ha_hi : ‖toEuclid a‖ ≤ 2 * A)
    (m : ℤ) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      L₀ ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ L₀ + 4) :
    (T.card : ℝ) ≤ (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d := by
  have hC1 : 0 ≤ diffC1 d := by dsimp [diffC1]; positivity
  have hC2 : 0 ≤ diffC2 d := by dsimp [diffC2]; positivity
  by_cases hAN : 8 * N ≤ A
  · have hmin : min A N = N := min_eq_right (by linarith)
    have hpow : N⁻¹ * N ^ d = N ^ (d - 1) := by
      have hd1 : d = 1 + (d - 1) := by omega
      conv_lhs => rw [hd1, pow_add, pow_one]
      field_simp [show N ≠ 0 by linarith]
    calc (T.card : ℝ) ≤ diffC1 d * N ^ (d - 1) :=
          card_waveDiff_case1_le hd hN hAN ha_lo m T hT
      _ = diffC1 d * (min A N)⁻¹ * N ^ d := by rw [hmin, mul_assoc, hpow]
      _ ≤ (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d := by gcongr; linarith
  · push Not at hAN
    have hinv : A⁻¹ ≤ (min A N)⁻¹ :=
      inv_anti₀ (lt_min (by linarith) (by linarith)) (min_le_left A N)
    calc (T.card : ℝ) ≤ diffC2 d * (A⁻¹ * N ^ d) :=
          card_waveDiff_case2_le hd hA hN hAN ha_lo ha_hi m T hT
      _ ≤ (diffC1 d + diffC2 d) * (A⁻¹ * N ^ d) := by gcongr; linarith
      _ ≤ (diffC1 d + diffC2 d) * ((min A N)⁻¹ * N ^ d) := by gcongr
      _ = (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d := by ring

/-! ### 4. Main Wave Difference Lattice Counting Theorem (Lemma 3.1(1)) -/

/-- Lemma 3.1(1) (`\label{counting:wave}`, `\eqref{counting:eq1}`): for every dimension $d \ge 3$,
there exists $C > 0$ such that for all dyadic scales $A, N \ge 1$, all $a \in \mathbb{Z}^d$ with
$A / 2 \le |a| \le 2 A$, and all $m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}
  \le C \min(A, N)^{-1} N^d.$$ -/
theorem wave_counting_diff {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ A N : ℝ, 1 ≤ A → 1 ≤ N →
      ∀ a : Fin d → ℤ, A / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * A →
        ∀ m : ℤ, (waveDiffCount d N a m : ℝ) ≤ C * (min A N)⁻¹ * N ^ d := by
  classical
  let C : ℝ := 1 + 2 * (diffC1 d + diffC2 d)
  have hC1 : 0 ≤ diffC1 d := by dsimp [diffC1]; positivity
  have hC2 : 0 ≤ diffC2 d := by dsimp [diffC2]; positivity
  refine ⟨C, by dsimp [C]; positivity, fun A N hA hN a ha_lo ha_hi m ↦ ?_⟩
  let S := (dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2
  have hred : (waveDiffCount d N a m : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast waveDiffCount_le_normDiff d N a m
  let S₀ := S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1
  let S₁ := S.filter fun n ↦ 1 ≤ ‖toEuclid (a + n)‖
  have hS_split : (S.card : ℝ) ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := by
    have hsub : S ⊆ S₀ ∪ S₁ := fun n hn ↦ by
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      rcases lt_or_ge ‖toEuclid (a + n)‖ 1 with h | h <;>
        [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)
  have hS₀_card : (S₀.card : ℝ) ≤ 1 * (min A N)⁻¹ * N ^ d := by
    have hsub0 : S₀ ⊆ {-a} := fun n hn ↦ by
      have hlt : ‖toEuclid (a + n)‖ < 1 := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_singleton]
      ext i
      have hi : |((a + n) i : ℝ)| ≤ ‖toEuclid (a + n)‖ := by
        simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid (a + n)) i
      have hint : |a i + n i| < 1 := by exact_mod_cast hi.trans_lt hlt
      have hzero : a i + n i = 0 := by rw [abs_lt] at hint; omega
      simp only [Pi.neg_apply]; omega
    have h1 : (S₀.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub0).trans (by simp)
    have hmin_le : min A N ≤ N := min_le_right A N
    have hmin_pos : 0 < min A N := lt_min (by linarith) (by linarith)
    have hN_le : N ≤ N ^ d := by
      simpa using pow_le_pow_right₀ hN (by omega : 1 ≤ d)
    have hprod : 1 ≤ 1 * (min A N)⁻¹ * N ^ d := by
      rw [one_mul, ← div_eq_inv_mul, one_le_div hmin_pos]
      exact hmin_le.trans hN_le
    exact h1.trans hprod
  let S_pos := S₁.filter fun n ↦ ‖toEuclid n‖ ≤ ‖toEuclid (a + n)‖
  let S_neg := S₁.filter fun n ↦ ‖toEuclid (a + n)‖ < ‖toEuclid n‖
  have hS₁_split : (S₁.card : ℝ) ≤ (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
    have hsub : S₁ ⊆ S_pos ∪ S_neg := fun n hn ↦ by
      simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
      rcases le_or_gt ‖toEuclid n‖ ‖toEuclid (a + n)‖ with h | h <;>
        [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_pos S_neg)
  have hS_pos_card : (S_pos.card : ℝ) ≤ (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d := by
    refine card_waveDiff_interval_le hd hA hN ha_lo ha_hi m S_pos
      (L₀ := ‖toEuclid a‖ - (m : ℝ) - 2) fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hn1, hle⟩
    rcases Finset.mem_filter.mp hn1 with ⟨hnS, han1⟩
    rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm2⟩
    have habs : |‖toEuclid (a + n)‖ - ‖toEuclid n‖| = ‖toEuclid (a + n)‖ - ‖toEuclid n‖ :=
      abs_of_nonneg (sub_nonneg.mpr hle)
    rw [abs_le] at hm2
    exact ⟨hn_shell, han1, abs_le.mpr hm2, by linarith, by linarith⟩
  have hS_neg_card : (S_neg.card : ℝ) ≤ (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d := by
    refine card_waveDiff_interval_le hd hA hN ha_lo ha_hi m S_neg
      (L₀ := ‖toEuclid a‖ + (m : ℝ) - 2) fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hn1, hlt⟩
    rcases Finset.mem_filter.mp hn1 with ⟨hnS, han1⟩
    rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm2⟩
    have habs : |‖toEuclid (a + n)‖ - ‖toEuclid n‖| = -(‖toEuclid (a + n)‖ - ‖toEuclid n‖) :=
      abs_of_neg (sub_neg.mpr hlt)
    rw [abs_le] at hm2
    exact ⟨hn_shell, han1, abs_le.mpr hm2, by linarith, by linarith⟩
  calc (waveDiffCount d N a m : ℝ)
      ≤ (S.card : ℝ) := hred
    _ ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := hS_split
    _ ≤ 1 * (min A N)⁻¹ * N ^ d +
          ((diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d +
            (diffC1 d + diffC2 d) * (min A N)⁻¹ * N ^ d) :=
          add_le_add hS₀_card (hS₁_split.trans (add_le_add hS_pos_card hS_neg_card))
    _ = C * (min A N)⁻¹ * N ^ d := by dsimp [C]; ring

end Papers.arxiv_2308_08411

end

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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave Equation Sum-Phase Lattice Counting Bound (Lemma 3.1(2))

Complete unconditional formalization of the wave sum-phase lattice counting estimate (Lemma 3.1(2),
`\label{counting:wave}`, `\eqref{counting:eq2}`) in dimensions $d \ge 3$ from Section 3.1.2 of
Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.08411».card_cylinder_inter_fiber_le`: intersection bound for lattice points
  in a dyadic shell and cylinder with uniformly bounded coordinate fibers.
* `Papers.«arxiv-2308.08411».wave_counting_sum`: unconditional proof of Lemma 3.1(2)
  (`waveSumCount d N a m ≤ C * N ^ (d - 1)` for $d \ge 3$ and $N \ge 1$).

## Source correspondence

* Section 3.1.2, Lemma 3.1(2) (`\label{counting:wave}`, `\eqref{counting:eq2}`):
  `card_cylinder_inter_fiber_le`, `wave_counting_sum`.
-/

public section

namespace Papers.arxiv_2308_08411

/-! ### 1. Combinatorial Interval, Product, and Fiber Counting Helpers -/

private lemma card_int_abs_sub_le {T : Finset ℤ} {c r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ x ∈ T, |(x : ℝ) - c| ≤ r) : (T.card : ℝ) ≤ 1 + 2 * r := by
  by_cases hne : T.Nonempty
  · let a := T.min' hne; let b := T.max' hne
    have hab : a ≤ b := Finset.min'_le T b (Finset.max'_mem T hne)
    have hsub : T ⊆ Finset.Icc a b := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hcard : (T.card : ℤ) ≤ b + 1 - a :=
      (Int.ofNat_le.mpr (Finset.card_le_card hsub)).trans_eq
        (Int.card_Icc_of_le (a := a) (b := b) (by omega))
    have ha := abs_le.mp (hT a (Finset.min'_mem T hne))
    have hb := abs_le.mp (hT b (Finset.max'_mem T hne))
    have hcast : (T.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have h1 : ((T.card : ℤ) : ℝ) ≤ ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hcard
      push_cast at h1; linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith

private lemma card_pi_coord_bound {ι : Type*} [Fintype ι]
    (T : Finset (ι → ℤ)) {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ j : ι, ((T.image fun f ↦ f j).card : ℝ) ≤ B) :
    (T.card : ℝ) ≤ B ^ Fintype.card ι := by
  classical
  have hsub : T ⊆ Fintype.piFinset fun j : ι ↦ T.image fun f ↦ f j := fun f hf ↦
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hcard : T.card ≤ ∏ j : ι, (T.image fun f ↦ f j).card :=
    (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset _)
  have hprod : ∏ j : ι, ((T.image fun f ↦ f j).card : ℝ) ≤ ∏ _j : ι, B := by
    refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hcoord a) ih (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hB
  calc (T.card : ℝ) ≤ ∏ j : ι, ((T.image fun f ↦ f j).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∏ _j : ι, B := hprod
    _ = B ^ Fintype.card ι := by simp

private lemma card_fiber_mul_bound {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) {A M : ℝ} (hM : 0 ≤ M)
    (himg : ((T.image f).card : ℝ) ≤ A)
    (hfib : ∀ y ∈ T.image f, ((T.filter fun x ↦ f x = y).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ A * M := by
  rw [Finset.card_eq_sum_card_image f T, Nat.cast_sum]
  calc ∑ y ∈ T.image f, ((T.filter fun x ↦ f x = y).card : ℝ)
      ≤ ∑ _y ∈ T.image f, M := Finset.sum_le_sum hfib
    _ = ((T.image f).card : ℝ) * M := by simp
    _ ≤ A * M := mul_le_mul_of_nonneg_right himg hM

private lemma card_biUnion_bool_le {d : ℕ} {α : Type*} [DecidableEq α]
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

private lemma sum_subtype_ne_eq_erase {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (∑ j : {j : Fin d // j ≠ i}, f j.1) = ∑ j ∈ Finset.univ.erase i, f j :=
  Finset.sum_bij (fun (j : {j : Fin d // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 2. Cylinder-Fiber Intersection Bound -/

private lemma unit_cylinder_approx_coord {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {n : Fin d → ℤ} {R' : ℝ} (z δ : ℝ)
    (hcyl : ∃ s : ℝ, ‖toEuclid n - s • u‖ ≤ R') {k j : Fin d} {η : ℝ}
    (hη : 0 < η) (hk : η ≤ |u.ofLp k|) (hzk : |(n k : ℝ) - z| ≤ δ) :
    |(n j : ℝ) - (u.ofLp j / u.ofLp k) * z| ≤ (1 + 1 / η) * R' + (1 / η) * δ := by
  obtain ⟨s, hs⟩ := hcyl
  have hcoord : ∀ i : Fin d, |(n i : ℝ) - s * u.ofLp i| ≤ R' := fun i ↦ by
    have h1 : |(toEuclid n - s • u).ofLp i| ≤ ‖toEuclid n - s • u‖ :=
      PiLp.norm_apply_le (toEuclid n - s • u) i
    simpa [PiLp.sub_apply, PiLp.smul_apply, toEuclid_apply, smul_eq_mul] using h1.trans hs
  have huk_pos : 0 < |u.ofLp k| := lt_of_lt_of_le hη hk
  have huk_ne : u.ofLp k ≠ 0 := abs_pos.mp huk_pos
  have huj : |u.ofLp j| ≤ 1 := by
    have h1 : |u.ofLp j| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u j
    linarith
  have hratio : |u.ofLp j / u.ofLp k| ≤ 1 / η := by
    rw [abs_div, one_div]
    calc |u.ofLp j| / |u.ofLp k| ≤ 1 / |u.ofLp k| := div_le_div_of_nonneg_right huj huk_pos.le
      _ = |u.ofLp k|⁻¹ := one_div _
      _ ≤ η⁻¹ := inv_anti₀ hη hk
  have hid : (n j : ℝ) - (u.ofLp j / u.ofLp k) * z =
      ((n j : ℝ) - s * u.ofLp j) -
        (u.ofLp j / u.ofLp k) * (((n k : ℝ) - s * u.ofLp k) - ((n k : ℝ) - z)) := by
    field_simp [huk_ne]; ring
  have hdiff : |((n k : ℝ) - s * u.ofLp k) - ((n k : ℝ) - z)| ≤ R' + δ :=
    (abs_sub _ _).trans (add_le_add (hcoord k) hzk)
  have hmul : |u.ofLp j / u.ofLp k| * |((n k : ℝ) - s * u.ofLp k) - ((n k : ℝ) - z)| ≤
      (1 / η) * (R' + δ) :=
    mul_le_mul hratio hdiff (abs_nonneg _) (by positivity)
  have htri : |(n j : ℝ) - (u.ofLp j / u.ofLp k) * z| ≤
      |(n j : ℝ) - s * u.ofLp j| +
        |u.ofLp j / u.ofLp k| * |((n k : ℝ) - s * u.ofLp k) - ((n k : ℝ) - z)| := by
    rw [hid]; exact (abs_sub _ _).trans_eq (by rw [abs_mul])
  linarith [hcoord j]

private lemma card_cylinder_inter_fiber_case1 {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    {N R' M : ℝ} (hN : 1 ≤ N) (hR'1 : 1 ≤ R') (hR'N : R' ≤ 2 * N) (hM : 0 ≤ M)
    (i₀ : Fin d) (hi₀ : 1 / (2 * Real.sqrt (d : ℝ)) ≤ |u.ofLp i₀|)
    (S : Finset (Fin d → ℤ))
    (hS_shell : ∀ n ∈ S, n ∈ dyadicShell d N)
    (hS_cyl : ∀ n ∈ S, ∃ s : ℝ, ‖toEuclid n - s • u‖ ≤ R')
    (hS_fiber : ∀ y : {j : Fin d // j ≠ i₀} → ℤ,
      ((S.filter fun n ↦ (fun j : {j : Fin d // j ≠ i₀} ↦ n j.1) = y).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤
      (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R' ^ (d - 2) * M := by
  classical
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hη_pos : 0 < 1 / (2 * Real.sqrt (d : ℝ)) := by positivity
  have hη_inv : 1 / (1 / (2 * Real.sqrt (d : ℝ))) = 2 * Real.sqrt (d : ℝ) := by field_simp
  let K : ℕ := Nat.floor R'
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hR'1)
  have hK_le : (K : ℝ) ≤ R' := Nat.floor_le (by positivity)
  have hK_half : R' / 2 ≤ (K : ℝ) := by
    have hlt : R' < (K : ℝ) + 1 := Nat.lt_floor_add_one R'
    have hk1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  let binOf : (Fin d → ℤ) → ℤ := fun n ↦ (n i₀) / (K : ℤ)
  have hbin_rem : ∀ n : Fin d → ℤ, |(n i₀ : ℝ) - (K : ℝ) * (binOf n : ℝ)| ≤ R' := fun n ↦ by
    have hmod : (n i₀) % (K : ℤ) + (K : ℤ) * ((n i₀) / (K : ℤ)) = n i₀ :=
      Int.emod_add_mul_ediv (n i₀) (K : ℤ)
    have h0 : (0 : ℤ) ≤ (n i₀) % (K : ℤ) := Int.emod_nonneg (n i₀) (by omega : (K : ℤ) ≠ 0)
    have hlt : (n i₀) % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos (n i₀) (by omega : (0 : ℤ) < K)
    have heq : (n i₀ : ℝ) - (K : ℝ) * (binOf n : ℝ) = (((n i₀) % (K : ℤ) : ℤ) : ℝ) := by
      have hcast : (((n i₀) % (K : ℤ) + (K : ℤ) * (binOf n) : ℤ) : ℝ) = ((n i₀ : ℤ) : ℝ) := by
        exact_mod_cast hmod
      push_cast at hcast; linarith
    rw [heq, abs_of_nonneg (by exact_mod_cast h0)]
    exact (by exact_mod_cast hlt.le : (((n i₀) % (K : ℤ) : ℤ) : ℝ) ≤ (K : ℝ)).trans hK_le
  have hbin_card : ((S.image binOf).card : ℝ) ≤ 5 + 8 * N / R' := by
    refine (card_int_abs_sub_le (c := 0) (r := 4 * N / R' + 2) (by positivity)
      fun q hq ↦ ?_).trans_eq (by ring)
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    have hni₀ : |(n i₀ : ℝ)| ≤ 2 * N := by
      have h1 : |(n i₀ : ℝ)| ≤ ‖toEuclid n‖ := by
        simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) i₀
      exact h1.trans (mem_dyadicShell_iff.mp (hS_shell n hn)).2
    have hmul : (K : ℝ) * |(binOf n : ℝ)| ≤ 2 * N + R' := by
      have h1 : |(K : ℝ) * (binOf n : ℝ)| ≤
          |(n i₀ : ℝ)| + |(n i₀ : ℝ) - (K : ℝ) * (binOf n : ℝ)| := by
        calc |(K : ℝ) * (binOf n : ℝ)|
            = |(n i₀ : ℝ) - ((n i₀ : ℝ) - (K : ℝ) * (binOf n : ℝ))| := by ring_nf
          _ ≤ |(n i₀ : ℝ)| + |(n i₀ : ℝ) - (K : ℝ) * (binOf n : ℝ)| := abs_sub _ _
      rw [abs_mul, abs_of_pos hK_pos] at h1; linarith [hbin_rem n]
    have hdiv : |(binOf n : ℝ)| ≤ (2 * N + R') / (R' / 2) :=
      ((le_div_iff₀' hK_pos).mpr hmul).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hK_half)
    have heq2 : (2 * N + R') / (R' / 2) = 4 * N / R' + 2 := by
      field_simp [show R' ≠ 0 by linarith]; ring
    simpa [sub_zero, heq2] using hdiv
  let proj : (Fin d → ℤ) → ({j : Fin d // j ≠ i₀} → ℤ) := fun n j ↦ n j.1
  have hbin_fib : ∀ q ∈ S.image binOf,
      ((S.filter fun n ↦ binOf n = q).card : ℝ) ≤
        ((3 + 8 * Real.sqrt (d : ℝ)) * R') ^ (d - 1) * M := by
    intro q _
    let Sq := S.filter fun n ↦ binOf n = q
    refine card_fiber_mul_bound Sq proj hM ?_ fun y _ ↦ ?_
    · have hcard_sub : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
        simp [Fintype.card_subtype_compl]
      rw [← hcard_sub]
      refine card_pi_coord_bound (Sq.image proj) (by positivity) fun j ↦ ?_
      refine (card_int_abs_sub_le (c := (u.ofLp j.1 / u.ofLp i₀) * ((K : ℝ) * (q : ℝ)))
        (r := (1 + 4 * Real.sqrt (d : ℝ)) * R') (by positivity) fun z hz ↦ ?_).trans
        (by nlinarith)
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnS, hbin_n⟩
      have hstep := unit_cylinder_approx_coord hu ((K : ℝ) * (q : ℝ)) R' (hS_cyl n hnS)
        hη_pos hi₀ (j := j.1) (by simpa [hbin_n] using hbin_rem n)
      rw [hη_inv] at hstep
      exact hstep.trans_eq (by ring)
    · have hsub : Sq.filter (fun n ↦ proj n = y) ⊆ S.filter (fun n ↦ proj n = y) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnSq, hpy⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnSq).1, hpy⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hS_fiber y)
  have hmain := card_fiber_mul_bound S binOf (by positivity) hbin_card hbin_fib
  have hd_split : d - 1 = 1 + (d - 2) := by omega
  have hR'_split : R' ^ (d - 1) = R' * R' ^ (d - 2) := by rw [hd_split, pow_add, pow_one]
  have hlin : (5 + 8 * N / R') * R' ≤ 30 * N := by
    have heq : (5 + 8 * N / R') * R' = 5 * R' + 8 * N := by field_simp [show R' ≠ 0 by linarith]
    linarith
  calc (S.card : ℝ)
      ≤ (5 + 8 * N / R') * (((3 + 8 * Real.sqrt (d : ℝ)) * R') ^ (d - 1) * M) := hmain
    _ = ((5 + 8 * N / R') * R') * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1) * R' ^ (d - 2) * M := by
          rw [mul_pow, hR'_split]; ring
    _ ≤ (30 * N) * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1) * R' ^ (d - 2) * M := by gcongr
    _ = (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R' ^ (d - 2) * M := by ring

private lemma card_cylinder_inter_fiber_case2 {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    {N R' M : ℝ} (hN : 1 ≤ N) (hR'1 : 1 ≤ R') (hM : 0 ≤ M)
    (i₀ : Fin d) (hi₀ : |u.ofLp i₀| < 1 / (2 * Real.sqrt (d : ℝ)))
    (S : Finset (Fin d → ℤ))
    (hS_shell : ∀ n ∈ S, n ∈ dyadicShell d N)
    (hS_cyl : ∀ n ∈ S, ∃ s : ℝ, ‖toEuclid n - s • u‖ ≤ R')
    (hS_fiber : ∀ y : {j : Fin d // j ≠ i₀} → ℤ,
      ((S.filter fun n ↦ (fun j : {j : Fin d // j ≠ i₀} ↦ n j.1) = y).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤
      (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R' ^ (d - 2) * M := by
  classical
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  obtain ⟨k, pos, hk_ge⟩ := exists_coord_ge_norm_div_sqrt (by omega : 1 ≤ d) u
  have hk_abs : 1 / Real.sqrt (d : ℝ) ≤ |u.ofLp k| := by
    rw [hu] at hk_ge
    have hsign : (if pos then (1 : ℝ) else -1) * u.ofLp k ≤ |u.ofLp k| := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]; exact neg_le_abs _
      · simp only [↓reduceIte, one_mul]; exact le_abs_self _
    exact hk_ge.trans hsign
  have hki₀ : k ≠ i₀ := by
    rintro rfl
    have hlt : 1 / (2 * Real.sqrt (d : ℝ)) < 1 / Real.sqrt (d : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) hd_pos (by linarith)
    linarith
  let proj : (Fin d → ℤ) → ({j : Fin d // j ≠ i₀} → ℤ) := fun n j ↦ n j.1
  let T : Finset ({j : Fin d // j ≠ i₀} → ℤ) := S.image proj
  let k' : {j : Fin d // j ≠ i₀} := ⟨k, hki₀⟩
  have hk_coord_card : ((T.image fun y ↦ y k').card : ℝ) ≤ 5 * N := by
    refine (card_int_abs_sub_le (c := 0) (r := 2 * N) (by positivity) fun z hz ↦ ?_).trans
      (by linarith)
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    have h1 : |(n k : ℝ)| ≤ ‖toEuclid n‖ := by
      simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) k
    simpa [proj, k'] using h1.trans (mem_dyadicShell_iff.mp (hS_shell n hn)).2
  have hk_fib_card : ∀ z ∈ T.image (fun y ↦ y k'),
      ((T.filter fun y ↦ y k' = z).card : ℝ) ≤
        ((3 + 2 * Real.sqrt (d : ℝ)) * R') ^ (d - 2) := by
    intro z _
    let Tz := T.filter fun y ↦ y k' = z
    let restProj : ({j : Fin d // j ≠ i₀} → ℤ) →
        ({j : {j : Fin d // j ≠ i₀} // j ≠ k'} → ℤ) := fun y j ↦ y j.1
    have hinj : Set.InjOn restProj Tz := fun y₁ hy₁ y₂ hy₂ hrest ↦ by
      ext j
      by_cases hjk : j = k'
      · subst hjk; exact (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
      · exact congrFun hrest ⟨j, hjk⟩
    have hcard_eq : (Tz.card : ℝ) = ((Tz.image restProj).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hcard_sub : Fintype.card {j : {j : Fin d // j ≠ i₀} // j ≠ k'} = d - 2 := by
      simp [Fintype.card_subtype_compl]; omega
    rw [← hcard_sub]
    refine card_pi_coord_bound (Tz.image restProj) (by positivity) fun j ↦ ?_
    refine (card_int_abs_sub_le (c := (u.ofLp j.1.1 / u.ofLp k) * (z : ℝ))
      (r := (1 + Real.sqrt (d : ℝ)) * R') (by positivity) fun w hw ↦ ?_).trans (by nlinarith)
    rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyT, hyk⟩
    rcases Finset.mem_image.mp hyT with ⟨n, hnS, rfl⟩
    have hstep := unit_cylinder_approx_coord hu (z : ℝ) 0 (hS_cyl n hnS)
      (by positivity : 0 < 1 / Real.sqrt (d : ℝ)) hk_abs (j := j.1.1)
      (by simp [show n k = z from hyk])
    have hinv : 1 / (1 / Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) := by field_simp
    rw [hinv] at hstep
    simpa [restProj, proj, show n k = z from hyk] using hstep.trans_eq (by ring)
  have hT_card : (T.card : ℝ) ≤ (5 * N) * ((3 + 2 * Real.sqrt (d : ℝ)) * R') ^ (d - 2) :=
    card_fiber_mul_bound T (fun y ↦ y k') (by positivity) hk_coord_card hk_fib_card
  have hS_card : (S.card : ℝ) ≤ (T.card : ℝ) * M :=
    card_fiber_mul_bound S proj hM le_rfl fun y _ ↦ hS_fiber y
  have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hbase_le : (3 + 2 * Real.sqrt (d : ℝ)) ^ (d - 2) ≤
      (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) (d - 2)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  calc (S.card : ℝ) ≤ (T.card : ℝ) * M := hS_card
    _ ≤ ((5 * N) * ((3 + 2 * Real.sqrt (d : ℝ)) * R') ^ (d - 2)) * M :=
          mul_le_mul_of_nonneg_right hT_card hM
    _ = (5 * (3 + 2 * Real.sqrt (d : ℝ)) ^ (d - 2)) * N * R' ^ (d - 2) * M := by
          rw [mul_pow]; ring
    _ ≤ (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R' ^ (d - 2) * M := by
          gcongr; linarith

/-- Cylinder-fiber intersection counting bound: if $S \subset \mathbb{Z}^d$ ($d \ge 2$) lies in
the dyadic shell $|n| \sim N$ and within distance $R \ge 1$ of a line $\mathbb{R} w$, and every
projection fiber along coordinate $i_0$ has cardinality at most $M$, then
$\#S \le 30 (3 + 8\sqrt{d})^{d-1} N R^{d-2} M$. -/
theorem card_cylinder_inter_fiber_le {d : ℕ} (hd : 2 ≤ d) (w : EuclideanSpace ℝ (Fin d))
    (hw : w ≠ 0) {N R M : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hM : 0 ≤ M) (i₀ : Fin d)
    (S : Finset (Fin d → ℤ))
    (hS_shell : ∀ n ∈ S, n ∈ dyadicShell d N)
    (hS_cyl : ∀ n ∈ S, ∃ t : ℝ, ‖toEuclid n - t • w‖ ≤ R)
    (hS_fiber : ∀ y : {j : Fin d // j ≠ i₀} → ℤ,
      ((S.filter fun n ↦ (fun j : {j : Fin d // j ≠ i₀} ↦ n j.1) = y).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤
      (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R ^ (d - 2) * M := by
  let R' : ℝ := min R (2 * N)
  have hR'1 : 1 ≤ R' := le_min hR (by linarith)
  have hR'N : R' ≤ 2 * N := min_le_right R (2 * N)
  have hR'R : R' ≤ R := min_le_left R (2 * N)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hS_cyl' : ∀ n ∈ S, ∃ s : ℝ, ‖toEuclid n - s • u‖ ≤ R' := fun n hn ↦ by
    by_cases hRle : R ≤ 2 * N
    · obtain ⟨t, ht⟩ := hS_cyl n hn
      refine ⟨t * ‖w‖, ?_⟩
      have heq : (t * ‖w‖) • u = t • w := by
        dsimp [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hw_pos.ne', mul_one]
      rw [heq]; exact ht.trans (le_min le_rfl hRle)
    · push Not at hRle
      refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact (mem_dyadicShell_iff.mp (hS_shell n hn)).2.trans (le_min hRle.le le_rfl)
  have hbound' : (S.card : ℝ) ≤
      (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R' ^ (d - 2) * M := by
    by_cases hi₀ : 1 / (2 * Real.sqrt (d : ℝ)) ≤ |u.ofLp i₀|
    · exact card_cylinder_inter_fiber_case1
        hd u hu hN hR'1 hR'N hM i₀ hi₀ S hS_shell hS_cyl' hS_fiber
    · push Not at hi₀
      exact card_cylinder_inter_fiber_case2 hd u hu hN hR'1 hM i₀ hi₀ S hS_shell hS_cyl' hS_fiber
  exact hbound'.trans (by gcongr)

/-! ### 3. Wave Sum Phase Gradient Decomposition and Counting Bound (Lemma 3.1(2)) -/

private lemma card_waveSum_grad_bucket_bound {d : ℕ} (hd : 1 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    (a : Fin d → ℤ) (m : ℤ) {η : ℝ} (hη : 0 < η) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ + ‖toEuclid n‖ - (m : ℝ)| ≤ 3 ∧
      η ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖) :
    ∃ B : Fin d → Bool → Finset (Fin d → ℤ),
      (T ⊆ Finset.univ.biUnion fun i ↦ ({true, false} : Finset Bool).biUnion fun pos ↦ B i pos) ∧
      (∀ i pos, B i pos ⊆ T) ∧
      (∀ i pos (y : {j : Fin d // j ≠ i} → ℤ),
        (((B i pos).filter fun n ↦ (fun j : {j : Fin d // j ≠ i} ↦ n j.1) = y).card : ℝ) ≤
          1 + 6 * Real.sqrt (d : ℝ) / η) := by
  classical
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  let grad : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n ↦
    ‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n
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
      0 < Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
      0 < Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) + Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - (m : ℝ)| ≤ 3 ∧
      η / Real.sqrt (d : ℝ) ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) +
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
      obtain ⟨hn_shell, han1, hm3, _⟩ := hT n hnT
      have hn_cube : n i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn_shell).1 i
      have hnorm_n : ‖toEuclid n‖ = Real.sqrt ((n i : ℝ) ^ 2 + ρ₀ ^ 2) := by
        have hsq : ‖toEuclid n‖ ^ 2 = (n i : ℝ) ^ 2 + ρ₀ ^ 2 := by
          rw [norm_toEuclid_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (n j : ℝ) ^ 2) (Finset.mem_univ i),
            ← sum_subtype_ne_eq_erase]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hny j]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hnorm_an : ‖toEuclid (a + n)‖ = Real.sqrt (((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2) := by
        have hsq : ‖toEuclid (a + n)‖ ^ 2 = ((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2 := by
          rw [norm_toEuclid_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ ((a + n) j : ℝ) ^ 2)
              (Finset.mem_univ i), ← sum_subtype_ne_eq_erase]
          have h0 : ((a + n) i : ℝ) ^ 2 = ((n i : ℝ) + c) ^ 2 := by
            simp only [Pi.add_apply, Int.cast_add, c]; ring
          rw [h0]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjk : n j.1 = y j := congrFun hny j
          simp [Pi.add_apply, hjk]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hgrad_coord : (grad n).ofLp i =
          ((n i : ℝ) + c) / Real.sqrt (((n i : ℝ) + c) ^ 2 + ρ₁ ^ 2) +
            (n i : ℝ) / Real.sqrt ((n i : ℝ) ^ 2 + ρ₀ ^ 2) := by
        dsimp [grad, c]
        simp only [toEuclid_apply, Pi.add_apply, Int.cast_add, inv_mul_eq_div, hnorm_n, hnorm_an]
        ring
      have hn_pos : 0 < ‖toEuclid n‖ := by linarith [(mem_dyadicShell_iff.mp hn_shell).1]
      refine Finset.mem_filter.mpr ⟨hn_cube, ?_, ?_, ?_, ?_⟩
      · rwa [← hnorm_n]
      · rw [← hnorm_an]; linarith
      · rwa [← hnorm_an, ← hnorm_n]
      · rwa [← hgrad_coord]
    have hcard_le : F.card ≤ S_fib.card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
    have hfib_le := card_waveSum_fiber_le M c ρ₀ ρ₁ (m : ℝ) (η / Real.sqrt (d : ℝ))
      (by positivity) pos
    have hdiv_eq : 1 + 6 / (η / Real.sqrt (d : ℝ)) = 1 + 6 * Real.sqrt (d : ℝ) / η := by
      field_simp [hη.ne', hd_pos.ne']
    exact (Nat.cast_le.mpr hcard_le).trans (hfib_le.trans_eq hdiv_eq)

private lemma card_waveSum_grad_unrestricted_le {d : ℕ} (hd : 1 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    (a : Fin d → ℤ) (m : ℤ) {η : ℝ} (hη : 0 < η) (T : Finset (Fin d → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ + ‖toEuclid n‖ - (m : ℝ)| ≤ 3 ∧
      η ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖) :
    (T.card : ℝ) ≤ (2 * (d : ℝ) * 7 ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ) / η)) * N ^ (d - 1) := by
  classical
  obtain ⟨B, hcov, hsubT, hfib⟩ := card_waveSum_grad_bucket_bound hd hN a m hη T hT
  let M : ℕ := Nat.ceil (2 * N)
  have hceil : (M : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hbase : ((2 * M + 1 : ℕ) : ℝ) ≤ 7 * N := by push_cast; linarith
  refine (card_biUnion_bool_le (C := (7 * N) ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ) / η))
    T B hcov fun i pos ↦ ?_).trans_eq (by rw [mul_pow]; ring)
  let proj : (Fin d → ℤ) → ({j : Fin d // j ≠ i} → ℤ) := fun n j ↦ n j.1
  refine card_fiber_mul_bound (B i pos) proj (by positivity) ?_ fun y _ ↦ hfib i pos y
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

private lemma card_waveSum_low_alt_le {d : ℕ} (hd : 3 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    {a : Fin d → ℤ} (ha : N / 4 ≤ ‖toEuclid a‖) (S_low : Finset (Fin d → ℤ))
    (hS : ∀ n ∈ S_low, n ∈ dyadicShell d N ∧
      ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖ ≤ 1) :
    (S_low.card : ℝ) ≤ (2 * 6 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * N ^ (d - 1) := by
  classical
  let cyl := (latticeCube d (Nat.ceil (2 * N))).filter fun n ↦
    ‖toEuclid n‖ ≤ 2 * N ∧ ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ≤ 6 * Real.sqrt N
  have hsub : S_low ⊆ cyl := fun n hn ↦ by
    obtain ⟨hn_shell, hΔ⟩ := hS n hn
    obtain ⟨hn1, hn2⟩ := mem_dyadicShell_iff.mp hn_shell
    obtain ⟨t, ht⟩ := waveSum_perp_le hN ha hn1 hn2
    have htsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ (6 * Real.sqrt N) ^ 2 := by
      have h1 : 36 * N * (‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) ≤ 36 * N * 1 :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      have hsq : (6 * Real.sqrt N) ^ 2 = 36 * N := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      linarith
    have htnorm : ‖toEuclid n - t • toEuclid a‖ ≤ 6 * Real.sqrt N := by
      nlinarith [norm_nonneg (toEuclid n - t • toEuclid a), Real.sqrt_nonneg N]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn_shell).1, hn2, t, htnorm⟩
  have hsqrt1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hcyl := card_lattice_cylinder_le (by omega : 1 ≤ d) (toEuclid a)
    (L := 2 * N) (R := 6 * Real.sqrt N) (by linarith) (by linarith)
  have hmin : (min (2 * N) (6 * Real.sqrt N)) ^ (d - 1) ≤ (6 * Real.sqrt N) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) (min_le_right _ _) (d - 1)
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
  calc (S_low.card : ℝ)
      ≤ (cyl.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * (min (2 * N) (6 * Real.sqrt N)) ^ (d - 1) := hcyl
    _ ≤ (4 + 2 * (d : ℝ)) ^ d * (2 * N) * (6 * Real.sqrt N) ^ (d - 1) := by gcongr
    _ = (2 * 6 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * (N * (Real.sqrt N) ^ (d - 1)) := by
          rw [mul_pow]; ring
    _ ≤ (2 * 6 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d) * N ^ (d - 1) := by gcongr

private lemma card_waveSum_high_alt_le {d : ℕ} (hd : 3 ≤ d) {N : ℝ} (hN : 1 ≤ N)
    {a : Fin d → ℤ} (ha : N / 4 ≤ ‖toEuclid a‖) (m : ℤ) (S_high : Finset (Fin d → ℤ))
    (hS : ∀ n ∈ S_high, n ∈ dyadicShell d N ∧
      1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ + ‖toEuclid n‖ - (m : ℝ)| ≤ 3 ∧
      1 < ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) :
    (S_high.card : ℝ) ≤
      (2 * (d : ℝ) * 7 ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ)) +
        2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
          16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 + 6 * Real.sqrt (d : ℝ))) * N ^ (d - 1) := by
  classical
  let Δ₁ : ℝ := max 1 ((m : ℝ) - ‖toEuclid a‖ - 3)
  have hΔ₁_ge1 : 1 ≤ Δ₁ := le_max_left _ _
  have hΔ_range : ∀ n ∈ S_high,
      Δ₁ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖ ∧
      ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖ ≤ 7 * Δ₁ := fun n hn ↦ by
    obtain ⟨_, _, hm3, hΔgt⟩ := hS n hn
    rw [abs_le] at hm3
    have hm_le : (m : ℝ) - ‖toEuclid a‖ - 3 ≤ Δ₁ := le_max_right _ _
    exact ⟨max_le hΔgt.le (by linarith), by linarith⟩
  have hgrad_sq : ∀ n ∈ S_high,
      Δ₁ / (2 * N) ≤
        ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := fun n hn ↦ by
    obtain ⟨hn_shell, han1, _, _⟩ := hS n hn
    obtain ⟨hn1, hn2⟩ := mem_dyadicShell_iff.mp hn_shell
    exact (div_le_div_of_nonneg_right (hΔ_range n hn).1 (by positivity)).trans
      (waveSum_grad_ge hN hn1 hn2 han1)
  by_cases hΔ_big : 2 * N < Δ₁
  · have h1 := card_waveSum_grad_unrestricted_le (by omega : 1 ≤ d) hN a m (η := 1) (by norm_num)
      S_high fun n hn ↦ by
        obtain ⟨hn_shell, han1, hm3, _⟩ := hS n hn
        have hgsq : 1 ≤
            ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 :=
          ((one_le_div (by positivity)).mpr hΔ_big.le).trans (hgrad_sq n hn)
        have hg1 : 1 ≤
            ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ := by
          nlinarith [norm_nonneg (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) +
            ‖toEuclid n‖⁻¹ • toEuclid n)]
        exact ⟨hn_shell, han1, hm3, hg1⟩
    rw [div_one] at h1
    have hpos2 : 0 ≤ 2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
        16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 + 6 * Real.sqrt (d : ℝ)) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · push Not at hΔ_big
    let η : ℝ := Real.sqrt (Δ₁ / (2 * N))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨B, hcov, hsubT, hfib⟩ := card_waveSum_grad_bucket_bound (by omega : 1 ≤ d) hN a m hη_pos
      S_high fun n hn ↦ by
        obtain ⟨hn_shell, han1, hm3, _⟩ := hS n hn
        have hsq := Real.sqrt_le_sqrt (hgrad_sq n hn)
        rw [Real.sqrt_sq (norm_nonneg _)] at hsq
        exact ⟨hn_shell, han1, hm3, hsq⟩
    let R : ℝ := 16 * Real.sqrt (N * Δ₁)
    have hR_ge1 : 1 ≤ R := by
      have h1 : 1 ≤ Real.sqrt (N * Δ₁) := Real.one_le_sqrt.mpr (by nlinarith)
      dsimp [R]; linarith
    let M : ℝ := 1 + 6 * Real.sqrt (d : ℝ) / η
    have hM_nonneg : 0 ≤ M := by positivity
    have ha_ne : toEuclid a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha; linarith
    have hsum := card_biUnion_bool_le S_high B hcov fun i pos ↦ by
      refine card_cylinder_inter_fiber_le (by omega : 2 ≤ d) (toEuclid a) ha_ne hN hR_ge1
        hM_nonneg i (B i pos) (fun n hn ↦ (hS n (hsubT i pos hn)).1) (fun n hn ↦ ?_)
        (fun y ↦ hfib i pos y)
      have hnS := hsubT i pos hn
      obtain ⟨hn1, hn2⟩ := mem_dyadicShell_iff.mp (hS n hnS).1
      obtain ⟨t, ht⟩ := waveSum_perp_le hN ha hn1 hn2
      refine ⟨t, ?_⟩
      have hsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ R ^ 2 := by
        have h1 : 36 * N * (‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) ≤
            36 * N * (7 * Δ₁) :=
          mul_le_mul_of_nonneg_left (hΔ_range n hnS).2 (by positivity)
        have hRsq : R ^ 2 = 256 * (N * Δ₁) := by
          dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith
      nlinarith [norm_nonneg (toEuclid n - t • toEuclid a)]
    have hη_eq : η = Real.sqrt Δ₁ / Real.sqrt (2 * N) := Real.sqrt_div (by positivity) (2 * N)
    have hM_le : M ≤ (1 + 6 * Real.sqrt (d : ℝ)) * (Real.sqrt (2 * N) / Real.sqrt Δ₁) := by
      have hratio_ge1 : 1 ≤ Real.sqrt (2 * N) / Real.sqrt Δ₁ :=
        (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt hΔ_big)
      have heq : 6 * Real.sqrt (d : ℝ) / η =
          (6 * Real.sqrt (d : ℝ)) * (Real.sqrt (2 * N) / Real.sqrt Δ₁) := by
        rw [hη_eq]; field_simp [show Real.sqrt Δ₁ ≠ 0 by positivity,
          show Real.sqrt (2 * N) ≠ 0 by positivity]
      dsimp [M]; rw [heq]; nlinarith [Real.sqrt_nonneg d]
    have hsqrt_prod : Real.sqrt (N * Δ₁) * (Real.sqrt (2 * N) / Real.sqrt Δ₁) =
        Real.sqrt 2 * N := by
      rw [Real.sqrt_mul (by positivity) Δ₁, Real.sqrt_mul (by norm_num) N]
      have hΔ_ne : Real.sqrt Δ₁ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hNsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
      calc Real.sqrt N * Real.sqrt Δ₁ * (Real.sqrt 2 * Real.sqrt N / Real.sqrt Δ₁)
          = Real.sqrt 2 * (Real.sqrt N * Real.sqrt N) * (Real.sqrt Δ₁ / Real.sqrt Δ₁) := by ring
        _ = Real.sqrt 2 * N := by rw [hNsq, div_self hΔ_ne, mul_one]
    have hsqrt_le : Real.sqrt (N * Δ₁) ≤ Real.sqrt 2 * N := by
      have h1 : N * Δ₁ ≤ (Real.sqrt 2 * N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hd2 : d - 2 = 1 + (d - 3) := by omega
    have hd1 : 1 + (1 + (d - 3)) = d - 1 := by omega
    have hR_pow : R ^ (d - 2) =
        16 ^ (d - 2) * (Real.sqrt (N * Δ₁) * (Real.sqrt (N * Δ₁)) ^ (d - 3)) := by
      rw [show R = 16 * Real.sqrt (N * Δ₁) from rfl, mul_pow]
      congr 1; rw [hd2, pow_add, pow_one]
    have hpow_le : (Real.sqrt (N * Δ₁)) ^ (d - 3) ≤ (Real.sqrt 2) ^ (d - 3) * N ^ (d - 3) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le (d - 3)
    have hcomb : N * R ^ (d - 2) * M ≤
        16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 + 6 * Real.sqrt (d : ℝ)) * N ^ (d - 1) := by
      calc N * R ^ (d - 2) * M
          ≤ N * (16 ^ (d - 2) * (Real.sqrt (N * Δ₁) * (Real.sqrt (N * Δ₁)) ^ (d - 3))) *
              ((1 + 6 * Real.sqrt (d : ℝ)) * (Real.sqrt (2 * N) / Real.sqrt Δ₁)) := by
            rw [← hR_pow]; gcongr
        _ = 16 ^ (d - 2) * (Real.sqrt (N * Δ₁)) ^ (d - 3) * (1 + 6 * Real.sqrt (d : ℝ)) *
              (Real.sqrt (N * Δ₁) * (Real.sqrt (2 * N) / Real.sqrt Δ₁)) * N := by ring
        _ ≤ 16 ^ (d - 2) * ((Real.sqrt 2) ^ (d - 3) * N ^ (d - 3)) * (1 + 6 * Real.sqrt (d : ℝ)) *
              (Real.sqrt 2 * N) * N := by rw [hsqrt_prod]; gcongr
        _ = 16 ^ (d - 2) * (Real.sqrt 2 * (Real.sqrt 2) ^ (d - 3)) * (1 + 6 * Real.sqrt (d : ℝ)) *
              (N * (N * N ^ (d - 3))) := by ring
        _ = 16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 + 6 * Real.sqrt (d : ℝ)) * N ^ (d - 1) := by
            rw [show Real.sqrt 2 * (Real.sqrt 2) ^ (d - 3) = (Real.sqrt 2) ^ (d - 2) by
              rw [hd2, pow_add, pow_one],
              show N * (N * N ^ (d - 3)) = N ^ (d - 1) by
                calc N * (N * N ^ (d - 3)) = N ^ (1 + (1 + (d - 3))) := by ring
                  _ = N ^ (d - 1) := by rw [hd1]]
    have hpos1 : 0 ≤ 2 * (d : ℝ) * 7 ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ)) * N ^ (d - 1) := by
      positivity
    calc (S_high.card : ℝ)
        ≤ (2 * (d : ℝ)) * ((30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) * N * R ^ (d - 2) * M) :=
          hsum
      _ = (2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1))) * (N * R ^ (d - 2) * M) := by
          ring
      _ ≤ (2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1))) *
            (16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) *
              (1 + 6 * Real.sqrt (d : ℝ)) * N ^ (d - 1)) := by gcongr
      _ ≤ (2 * (d : ℝ) * 7 ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ)) +
            2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
              16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 +
                6 * Real.sqrt (d : ℝ))) * N ^ (d - 1) := by
          linarith

/-- Lemma 3.1(2) (`\label{counting:wave}`, `\eqref{counting:eq2}`): for every dimension $d \ge 3$,
there exists $C > 0$ such that for all dyadic scales $N \ge 1$, all $a \in \mathbb{Z}^d$, and all
$m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ |\langle a + n \rangle + \langle n \rangle - m| \le 1\}
  \le C N^{d - 1}.$$ -/
theorem wave_counting_sum {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ,
      ∀ m : ℤ, (waveSumCount d N a m : ℝ) ≤ C * N ^ (d - 1) := by
  classical
  let C_fib : ℝ := 2 * (d : ℝ) * 7 ^ (d - 1) * (1 + 6 * Real.sqrt (d : ℝ))
  let C_cyl : ℝ := 2 * 6 ^ (d - 1) * (4 + 2 * (d : ℝ)) ^ d
  let C_inter : ℝ := 2 * (d : ℝ) * (30 * (3 + 8 * Real.sqrt (d : ℝ)) ^ (d - 1)) *
    16 ^ (d - 2) * (Real.sqrt 2) ^ (d - 2) * (1 + 6 * Real.sqrt (d : ℝ))
  refine ⟨1 + C_fib + C_cyl + C_inter, by positivity, fun N hN a m ↦ ?_⟩
  let S := (dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ + ‖toEuclid n‖ - (m : ℝ)| ≤ 3
  have hred : (waveSumCount d N a m : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast waveSumCount_le_normSum d N a m
  let S₀ := S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1
  let S₁ := S.filter fun n ↦ 1 ≤ ‖toEuclid (a + n)‖
  have hS_split : (S.card : ℝ) ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := by
    have hsub : S ⊆ S₀ ∪ S₁ := fun n hn ↦ by
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      rcases lt_or_ge ‖toEuclid (a +
        n)‖ 1 with h | h <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)
  have hS₀_card : (S₀.card : ℝ) ≤ 1 * N ^ (d - 1) := by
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
    exact h1.trans (by simpa using one_le_pow₀ hN (n := d - 1))
  have hS₁_card : (S₁.card : ℝ) ≤ (C_fib + C_cyl + C_inter) * N ^ (d - 1) := by
    by_cases ha : ‖toEuclid a‖ < N / 4
    · have hA := card_waveSum_grad_unrestricted_le (by omega : 1 ≤ d) hN a m (η := 1) (by norm_num)
        S₁ fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnS, han1⟩
          rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm3⟩
          have hgsq := (waveSum_grad_small_a hN ha (mem_dyadicShell_iff.mp hn_shell).1).2
          have hg1 : 1 ≤
              ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ := by
            nlinarith [norm_nonneg (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) +
              ‖toEuclid n‖⁻¹ • toEuclid n)]
          exact ⟨hn_shell, han1, hm3, hg1⟩
      rw [div_one] at hA
      have hcyl0 : 0 ≤ C_cyl := by dsimp [C_cyl]; positivity
      have hinter0 : 0 ≤ C_inter := by dsimp [C_inter]; positivity
      exact hA.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push Not at ha
      let S_low := S₁.filter fun n ↦ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖ ≤ 1
      let S_high := S₁.filter fun n ↦ 1 < ‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖
      have hS₁_split : (S₁.card : ℝ) ≤ (S_low.card : ℝ) + (S_high.card : ℝ) := by
        have hsub : S₁ ⊆ S_low ∪ S_high := fun n hn ↦ by
          simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter]
          rcases le_or_gt (‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) 1 with h | h <;>
            [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩]
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_low S_high)
      have hlow := card_waveSum_low_alt_le hd hN ha S_low fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hn1, hΔ⟩
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1, hΔ⟩
      have hhigh := card_waveSum_high_alt_le hd hN ha m S_high fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hn1, hΔ⟩
        rcases Finset.mem_filter.mp hn1 with ⟨hnS, han1⟩
        rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm3⟩
        exact ⟨hn_shell, han1, hm3, hΔ⟩
      calc (S₁.card : ℝ) ≤ (S_low.card : ℝ) + (S_high.card : ℝ) := hS₁_split
        _ ≤ C_cyl * N ^ (d - 1) + (C_fib + C_inter) * N ^ (d - 1) := add_le_add hlow hhigh
        _ = (C_fib + C_cyl + C_inter) * N ^ (d - 1) := by ring
  calc (waveSumCount d N a m : ℝ) ≤ (S.card : ℝ) := hred
    _ ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := hS_split
    _ ≤ 1 * N ^ (d - 1) + (C_fib + C_cyl + C_inter) * N ^ (d - 1) := add_le_add hS₀_card hS₁_card
    _ = (1 + C_fib + C_cyl + C_inter) * N ^ (d - 1) := by ring

end Papers.arxiv_2308_08411

end

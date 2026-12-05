module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03432.Defs

/-!
# Periodicity Structure of Boundary-Law Solutions

Formalizes the periodicity theorems and corollaries for translation-invariant boundary laws
(Eq. `e3`) and $2$-periodic tree boundary laws (Eq. `e18`), together with the counterexamples
showing that odd-$q$ periodicity requires $q$-periodicity of the activity sequence $\lambda$.

## Main declarations

* `IsTISolution.activity_periodic_of_even`,
  `IsTISolution.not_odd_periodic_of_activity_periodic`: Lemma 1 (activity periodicity for even $q$
  and non-existence of odd-$q$-periodic solutions when $\lambda$ is $q$-periodic).
* `odd_periodic_counterexample`: $q = 1$ counterexample showing Lemma 1 fails for odd $q$ without
  assuming $\lambda_{i+q} = \lambda_i$.
* `IsTIBoundaryLaw.activity_mem_range_of_even`, `IsTIBoundaryLaw.two_periodic_activity_eq`,
  `IsTIBoundaryLaw.two_periodic_form`, `IsTIBoundaryLaw.four_periodic_form`: Corollaries 1–3.
* `IsTwoPeriodicTreeSolution.activity_periodic_of_even`,
  `IsTwoPeriodicTreeSolution.not_odd_periodic_of_activity_periodic`,
  `odd_periodic_pair_counterexample`: Lemma 3 and its odd-$q$ counterexample.
* `IsTwoPeriodicTreeBoundaryLaw.activity_mem_range_of_even`,
  `IsTwoPeriodicTreeBoundaryLaw.two_periodic_activity_eq`,
  `IsTwoPeriodicTreeBoundaryLaw.two_periodic_form`,
  `IsTwoPeriodicTreeBoundaryLaw.four_periodic_form`: Corollaries 4–6.

## Source correspondence

* Section 2 (`Lemma 1`, `Corollary 1`, `Corollary 2`, `Corollary 3`):
  `IsTISolution.activity_periodic_of_even`, `IsTISolution.not_odd_periodic_of_activity_periodic`,
  `IsTIBoundaryLaw.activity_mem_range_of_even`, `IsTIBoundaryLaw.two_periodic_activity_eq`,
  `IsTIBoundaryLaw.two_periodic_form`, `IsTIBoundaryLaw.four_periodic_form`.
* Section 3 (`Lemma 3`, `Corollary 4`, `Corollary 5`, `Corollary 6`):
  `IsTwoPeriodicTreeSolution.activity_periodic_of_even`,
  `IsTwoPeriodicTreeSolution.not_odd_periodic_of_activity_periodic`,
  `IsTwoPeriodicTreeBoundaryLaw.activity_mem_range_of_even`,
  `IsTwoPeriodicTreeBoundaryLaw.two_periodic_activity_eq`,
  `IsTwoPeriodicTreeBoundaryLaw.two_periodic_form`,
  `IsTwoPeriodicTreeBoundaryLaw.four_periodic_form`.

## Formalization Notes

* Lemma 1, Corollary 1, Lemma 3, and Corollary 4 (`arXiv:2307.03432`): for odd $q$, the assertions
  $\lambda_{i+q} = \lambda_i$, $\lambda_i \in \{1, \lambda_1, \dots, \lambda_{q-1}\}$, and
  non-existence of $q$-periodic solutions fail without assuming $\lambda_{i+q} = \lambda_i$ (or
  `Even q`); see `odd_periodic_counterexample` and `odd_periodic_pair_counterexample`.
-/

public section

namespace Papers.arxiv_2307_03432

/-! ### Integer Periodicity Helpers -/

private lemma periodic_add_mul_nat {α : Type*} {f : ℤ → α} {q : ℕ}
    (hf : ∀ i : ℤ, f (i + q) = f i) (i : ℤ) (n : ℕ) :
    f (i + (n : ℤ) * q) = f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : i + ((n + 1 : ℕ) : ℤ) * q = (i + (n : ℤ) * q) + q := by
      push_cast
      ring
    rw [heq, hf, ih]

private lemma periodic_sub_mul_nat {α : Type*} {f : ℤ → α} {q : ℕ}
    (hf : ∀ i : ℤ, f (i + q) = f i) (i : ℤ) (n : ℕ) :
    f (i - (n : ℤ) * q) = f i := by
  have h := periodic_add_mul_nat hf (i - (n : ℤ) * q) n
  simpa using h.symm

private lemma periodic_add_mul_int {α : Type*} {f : ℤ → α} {q : ℕ}
    (hf : ∀ i : ℤ, f (i + q) = f i) (i m : ℤ) :
    f (i + m * q) = f i := by
  cases m with
  | ofNat n => exact periodic_add_mul_nat hf i n
  | negSucc n =>
    have heq : i + Int.negSucc n * (q : ℤ) = i - ((n + 1 : ℕ) : ℤ) * q := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [heq]
    exact periodic_sub_mul_nat hf i (n + 1)

private lemma periodic_eq_mod {α : Type*} {f : ℤ → α} {q : ℕ}
    (hf : ∀ i : ℤ, f (i + q) = f i) (i : ℤ) :
    f i = f (i % (q : ℤ)) := by
  have hdiv : i % (q : ℤ) + (i / (q : ℤ)) * (q : ℤ) = i := by
    have := Int.emod_add_mul_ediv i (q : ℤ)
    linarith
  calc f i = f (i % (q : ℤ) + (i / (q : ℤ)) * (q : ℤ)) := by rw [hdiv]
    _ = f (i % (q : ℤ)) := periodic_add_mul_int hf _ _

/-! ### Translation-Invariant Periodicity -/

/-- If `z` is a positive translation-invariant boundary-law solution (`IsTISolution k lam z`) and
`z (i + q) = z i` for an even period `q`, then `lam (i + q) = lam i` for all `i : ℤ`. -/
theorem IsTISolution.activity_periodic_of_even {k q : ℕ} {lam z : ℤ → ℝ}
    (hz : IsTISolution k lam z) (hq_even : Even q) (hper : ∀ i : ℤ, z (i + q) = z i) :
    ∀ i : ℤ, lam (i + q) = lam i := by
  rw [isTISolution_def] at hz
  obtain ⟨m, rfl⟩ := hq_even
  have hz_pos := hz.1
  intro i
  rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hidx : j + j + ((m + m : ℕ) : ℤ) = 2 * (j + m) := by push_cast; ring
    have hidx2 : j + j = 2 * j := by ring
    rw [hidx, hidx2]
    have h1 := (hz.2 (j + m)).2
    have h2 := (hz.2 j).2
    have hnum1 : z (2 * (j + m) - 1) = z (2 * j - 1) := by
      have : 2 * (j + m) - 1 = (2 * j - 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    have hnum2 : z (2 * (j + m) + 1) = z (2 * j + 1) := by
      have : 2 * (j + m) + 1 = (2 * j + 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    have hleft : z (2 * (j + m)) = z (2 * j) := by
      have : 2 * (j + m) = 2 * j + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    rw [hleft, hnum1, hnum2] at h1
    have hden_pos : 0 < z (-1) + z 1 := add_pos (hz_pos (-1)) (hz_pos 1)
    have hbase_pos : 0 < ((z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1)) ^ k :=
      pow_pos (div_pos (add_pos (hz_pos _) (hz_pos _)) hden_pos) k
    exact mul_right_cancel₀ (ne_of_gt hbase_pos) (h1.symm.trans h2)
  · have hidx : 2 * j + 1 + ((m + m : ℕ) : ℤ) = 2 * (j + m) + 1 := by push_cast; ring
    rw [hidx]
    have h1 := (hz.2 (j + m)).1
    have h2 := (hz.2 j).1
    have hnum0 : z (2 * (j + m)) = z (2 * j) := by
      have : 2 * (j + m) = 2 * j + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    have hnum1 : z (2 * (j + m) + 1) = z (2 * j + 1) := by
      have : 2 * (j + m) + 1 = (2 * j + 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    have hnum2 : z (2 * (j + m) + 2) = z (2 * j + 2) := by
      have : 2 * (j + m) + 2 = (2 * j + 2) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this, hper]
    have hcomb : z (2 * j + 1) =
        lam (2 * (j + m) + 1) *
          ((z (2 * j) + z (2 * j + 1) + z (2 * j + 2)) / (z (-1) + z 1)) ^ k := by
      simpa only [hnum1, hnum0, hnum2] using h1
    have hden_pos : 0 < z (-1) + z 1 := add_pos (hz_pos (-1)) (hz_pos 1)
    have hbase_pos :
        0 < ((z (2 * j) + z (2 * j + 1) + z (2 * j + 2)) / (z (-1) + z 1)) ^ k :=
      pow_pos (div_pos (add_pos (add_pos (hz_pos _) (hz_pos _)) (hz_pos _)) hden_pos) k
    exact mul_right_cancel₀ (ne_of_gt hbase_pos) (hcomb.symm.trans h2)

/-- For `1 ≤ k`, positive activities `lam` satisfying `lam (i + q) = lam i`, and odd `q`, the
translation-invariant boundary-law system has no `q`-periodic positive solution. -/
theorem IsTISolution.not_odd_periodic_of_activity_periodic {k q : ℕ} {lam z : ℤ → ℝ}
    (hk : 1 ≤ k) (hlam_pos : ∀ i : ℤ, 0 < lam i) (hz : IsTISolution k lam z)
    (hq_odd : Odd q) (hlam_per : ∀ i : ℤ, lam (i + q) = lam i) :
    ¬ IsSpinPeriodic q z := by
  rw [isTISolution_def] at hz
  intro hsp
  rw [isSpinPeriodic_iff] at hsp
  obtain ⟨_, hper⟩ := hsp
  obtain ⟨m, rfl⟩ := hq_odd
  have hz_pos := hz.1
  let j : ℤ := (m : ℤ) + 1
  have hj_idx : 2 * j = 1 + ((2 * m + 1 : ℕ) : ℤ) := by
    dsimp [j]
    ring
  have hodd0 := (hz.2 0).1
  norm_num at hodd0
  have hevenj := (hz.2 j).2
  have hz_eq : z (2 * j) = z 1 := by
    rw [hj_idx]
    exact hper 1
  have hlam_eq : lam (2 * j) = lam 1 := by
    rw [hj_idx]
    exact hlam_per 1
  rw [hz_eq, hlam_eq] at hevenj
  have hpow_eq :
      ((z 0 + z 1 + z 2) / (z (-1) + z 1)) ^ k =
        ((z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1)) ^ k :=
    mul_left_cancel₀ (ne_of_gt (hlam_pos 1)) (hodd0.symm.trans hevenj)
  have hden_pos : 0 < z (-1) + z 1 := add_pos (hz_pos (-1)) (hz_pos 1)
  have hnonneg1 : 0 ≤ (z 0 + z 1 + z 2) / (z (-1) + z 1) :=
    div_nonneg (add_nonneg (add_nonneg (le_of_lt (hz_pos _)) (le_of_lt (hz_pos _)))
      (le_of_lt (hz_pos _))) (le_of_lt hden_pos)
  have hnonneg2 : 0 ≤ (z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1) :=
    div_nonneg (add_nonneg (le_of_lt (hz_pos _)) (le_of_lt (hz_pos _))) (le_of_lt hden_pos)
  have hfrac_eq :
      (z 0 + z 1 + z 2) / (z (-1) + z 1) =
        (z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1) :=
    (pow_left_inj₀ hnonneg1 hnonneg2 (by omega)).1 hpow_eq
  have hnum_eq : z 0 + z 1 + z 2 = z (2 * j - 1) + z (2 * j + 1) :=
    (div_left_inj₀ (ne_of_gt hden_pos)).1 hfrac_eq
  have hshift1 : z (2 * j - 1) = z 0 := by
    have : 2 * j - 1 = 0 + ((2 * m + 1 : ℕ) : ℤ) := by dsimp [j]; ring
    rw [this]
    exact hper 0
  have hshift2 : z (2 * j + 1) = z 2 := by
    have : 2 * j + 1 = 2 + ((2 * m + 1 : ℕ) : ℤ) := by dsimp [j]; ring
    rw [this]
    exact hper 2
  rw [hshift1, hshift2] at hnum_eq
  have hz1_zero : z 1 = 0 := by linarith
  exact (ne_of_gt (hz_pos 1)) hz1_zero

/-- Counterexample for odd spin period $q = 1$ without assuming $\lambda_{i+q} = \lambda_i$: the
constant sequence $z_i = 1$ forms a normalized translation-invariant boundary law for
$\lambda_{2i} = 1$, $\lambda_{2i+1} = (2/3)^k$, yet $\lambda_{0+1} \neq \lambda_0$ when
$k \ge 1$. -/
theorem odd_periodic_counterexample (k : ℕ) (hk : 1 ≤ k) :
    let z : ℤ → ℝ := fun _ ↦ 1
    let lam : ℤ → ℝ := fun i ↦ if Even i then 1 else ((2 : ℝ) / 3) ^ k
    (∀ i : ℤ, 0 < lam i) ∧ IsTIBoundaryLaw k lam z ∧ IsSpinPeriodic 1 z ∧
      lam (0 + 1) ≠ lam 0 := by
  intro z lam
  have hlam_pos : ∀ i : ℤ, 0 < lam i := by
    intro i
    dsimp [lam]
    split_ifs
    · exact zero_lt_one
    · positivity
  rw [isTIBoundaryLaw_def, isTISolution_def, isSpinPeriodic_iff]
  refine ⟨hlam_pos, ⟨⟨fun _ ↦ zero_lt_one, fun i ↦ ?_⟩, rfl, ?_⟩, ⟨Nat.one_pos, fun _ ↦ rfl⟩, ?_⟩
  · have hev : Even (2 * i) := even_two_mul i
    have hodd : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
    simp only [z, lam, hev, hodd, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have hbase : ((1 + 1 + 1 : ℝ) / (1 + 1)) = 3 / 2 := by norm_num
      rw [hbase, ← mul_pow]
      norm_num
    · have hbase : ((1 + 1 : ℝ) / (1 + 1)) = 1 := by norm_num
      rw [hbase, one_pow, mul_one]
  · simp [lam]
  · have h1 : ¬ Even (1 : ℤ) := by decide
    have he0 : Even (0 : ℤ) := Even.zero
    simp only [zero_add, lam, h1, he0, ↓reduceIte]
    exact ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

/-- For an even-periodic normalized translation-invariant boundary law, every activity $\lambda_i$
lies in $\{1, \lambda_1, \dots, \lambda_{q-1}\}$. -/
theorem IsTIBoundaryLaw.activity_mem_range_of_even {k q : ℕ} {lam z : ℤ → ℝ}
    (hz : IsTIBoundaryLaw k lam z) (hq_pos : 0 < q) (hq_even : Even q)
    (hper : IsSpinPeriodic q z) (i : ℤ) :
    lam i ∈ Set.image (fun r : ℕ ↦ lam (r : ℤ)) (Finset.range q) := by
  rw [isTIBoundaryLaw_def] at hz
  rw [isSpinPeriodic_iff] at hper
  have hlam_per : ∀ j : ℤ, lam (j + q) = lam j :=
    hz.1.activity_periodic_of_even hq_even hper.2
  rw [periodic_eq_mod hlam_per i]
  have hmod_nonneg : 0 ≤ i % (q : ℤ) :=
    Int.emod_nonneg i (Nat.cast_ne_zero.2 (Nat.ne_of_gt hq_pos))
  have hmod_lt : i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos i (Nat.cast_pos.2 hq_pos)
  refine ⟨(i % (q : ℤ)).toNat, Finset.mem_coe.2 (Finset.mem_range.2 ?_), ?_⟩
  · exact (Int.toNat_lt hmod_nonneg).2 hmod_lt
  · exact congrArg lam (Int.toNat_of_nonneg hmod_nonneg)

/-- For a $2$-periodic normalized translation-invariant boundary law, $\lambda_{2i} = 1$ and
$\lambda_{2i+1} = \lambda_1$ for all $i \in \mathbb{Z}$. -/
theorem IsTIBoundaryLaw.two_periodic_activity_eq {k : ℕ} {lam z : ℤ → ℝ}
    (hz : IsTIBoundaryLaw k lam z) (hper : IsSpinPeriodic 2 z) (i : ℤ) :
    lam (2 * i) = 1 ∧ lam (2 * i + 1) = lam 1 := by
  rw [isTIBoundaryLaw_def] at hz
  rw [isSpinPeriodic_iff] at hper
  have hlam_per : ∀ j : ℤ, lam (j + (2 : ℕ)) = lam j :=
    hz.1.activity_periodic_of_even even_two hper.2
  refine ⟨?_, ?_⟩
  · have heq : 2 * i = 0 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hlam_per, hz.2.2]
  · have heq : 2 * i + 1 = 1 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hlam_per]

/-- Every $2$-periodic normalized translation-invariant boundary law satisfies $z_{2i} = 1$ and
$z_{2i+1} = z_1$ for all $i \in \mathbb{Z}$. -/
theorem IsTIBoundaryLaw.two_periodic_form {k : ℕ} {lam z : ℤ → ℝ}
    (hz : IsTIBoundaryLaw k lam z) (hper : IsSpinPeriodic 2 z) (i : ℤ) :
    z (2 * i) = 1 ∧ z (2 * i + 1) = z 1 := by
  rw [isTIBoundaryLaw_def] at hz
  rw [isSpinPeriodic_iff] at hper
  refine ⟨?_, ?_⟩
  · have heq : 2 * i = 0 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2, hz.2.1]
  · have heq : 2 * i + 1 = 1 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2]

/-- Every $4$-periodic normalized translation-invariant boundary law satisfies $z_{4i} = 1$,
$z_{4i+1} = z_1$, $z_{4i+2} = \lambda_2$, and $z_{4i+3} = z_3$ for all $i \in \mathbb{Z}$. -/
theorem IsTIBoundaryLaw.four_periodic_form {k : ℕ} {lam z : ℤ → ℝ}
    (hz : IsTIBoundaryLaw k lam z) (hper : IsSpinPeriodic 4 z) (i : ℤ) :
    z (4 * i) = 1 ∧ z (4 * i + 1) = z 1 ∧ z (4 * i + 2) = lam 2 ∧ z (4 * i + 3) = z 3 := by
  rw [isTIBoundaryLaw_def, isTISolution_def] at hz
  rw [isSpinPeriodic_iff] at hper
  have hz3_eq : z 3 = z (-1) := by
    have := hper.2 (-1)
    norm_num at this
    exact this
  have hz2_eq : z 2 = lam 2 := by
    have hev1 := (hz.1.2 1).2
    norm_num at hev1
    rw [hz3_eq, add_comm (z 1) (z (-1)), div_self (ne_of_gt (add_pos (hz.1.1 (-1)) (hz.1.1 1))),
      one_pow, mul_one] at hev1
    exact hev1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : 4 * i = 0 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2, hz.2.1]
  · have heq : 4 * i + 1 = 1 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2]
  · have heq : 4 * i + 2 = 2 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2, hz2_eq]
  · have heq : 4 * i + 3 = 3 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper.2]

/-! ### Two-Periodic Tree Periodicity -/

/-- If `(z, zt)` is a positive $2$-periodic tree boundary-law solution and
`(z (i + q), zt (i + q)) = (z i, zt i)` for an even period `q`, then `lam (i + q) = lam i`. -/
theorem IsTwoPeriodicTreeSolution.activity_periodic_of_even {k q : ℕ} {lam z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeSolution k lam z zt) (hq_even : Even q)
    (hper : IsPairSpinPeriodic q z zt) :
    ∀ i : ℤ, lam (i + q) = lam i := by
  rw [isTwoPeriodicTreeSolution_def] at hz
  rw [isPairSpinPeriodic_iff] at hper
  obtain ⟨m, rfl⟩ := hq_even
  have hzt_pos := hz.2.1
  intro i
  rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hidx : j + j + ((m + m : ℕ) : ℤ) = 2 * (j + m) := by push_cast; ring
    have hidx2 : j + j = 2 * j := by ring
    rw [hidx, hidx2]
    have h1 := (hz.2.2 (j + m)).2.2.1
    have h2 := (hz.2.2 j).2.2.1
    have hnum1 : zt (2 * (j + m) - 1) = zt (2 * j - 1) := by
      have : 2 * (j + m) - 1 = (2 * j - 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).2
    have hnum2 : zt (2 * (j + m) + 1) = zt (2 * j + 1) := by
      have : 2 * (j + m) + 1 = (2 * j + 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).2
    have hleft : z (2 * (j + m)) = z (2 * j) := by
      have : 2 * (j + m) = 2 * j + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).1
    rw [hleft, hnum1, hnum2] at h1
    have hden_pos : 0 < zt (-1) + zt 1 := add_pos (hzt_pos (-1)) (hzt_pos 1)
    have hbase_pos : 0 < ((zt (2 * j - 1) + zt (2 * j + 1)) / (zt (-1) + zt 1)) ^ k :=
      pow_pos (div_pos (add_pos (hzt_pos _) (hzt_pos _)) hden_pos) k
    exact mul_right_cancel₀ (ne_of_gt hbase_pos) (h1.symm.trans h2)
  · have hidx : 2 * j + 1 + ((m + m : ℕ) : ℤ) = 2 * (j + m) + 1 := by push_cast; ring
    rw [hidx]
    have h1 := (hz.2.2 (j + m)).1
    have h2 := (hz.2.2 j).1
    have hnum0 : zt (2 * (j + m)) = zt (2 * j) := by
      have : 2 * (j + m) = 2 * j + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).2
    have hnum1 : zt (2 * (j + m) + 1) = zt (2 * j + 1) := by
      have : 2 * (j + m) + 1 = (2 * j + 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).2
    have hnum2 : zt (2 * (j + m) + 2) = zt (2 * j + 2) := by
      have : 2 * (j + m) + 2 = (2 * j + 2) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).2
    have hleft : z (2 * (j + m) + 1) = z (2 * j + 1) := by
      have : 2 * (j + m) + 1 = (2 * j + 1) + ((m + m : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact (hper.2 _).1
    rw [hleft, hnum0, hnum1, hnum2] at h1
    have hden_pos : 0 < zt (-1) + zt 1 := add_pos (hzt_pos (-1)) (hzt_pos 1)
    have hbase_pos :
        0 < ((zt (2 * j) + zt (2 * j + 1) + zt (2 * j + 2)) / (zt (-1) + zt 1)) ^ k :=
      pow_pos (div_pos (add_pos (add_pos (hzt_pos _) (hzt_pos _)) (hzt_pos _)) hden_pos) k
    exact mul_right_cancel₀ (ne_of_gt hbase_pos) (h1.symm.trans h2)

/-- For `1 ≤ k`, positive activities `lam` satisfying `lam (i + q) = lam i`, and odd `q`, the
$2$-periodic tree boundary-law system has no `q`-periodic positive solution. -/
theorem IsTwoPeriodicTreeSolution.not_odd_periodic_of_activity_periodic {k q : ℕ}
    {lam z zt : ℤ → ℝ} (hk : 1 ≤ k) (hlam_pos : ∀ i : ℤ, 0 < lam i)
    (hz : IsTwoPeriodicTreeSolution k lam z zt) (hq_odd : Odd q)
    (hlam_per : ∀ i : ℤ, lam (i + q) = lam i) :
    ¬ IsPairSpinPeriodic q z zt := by
  rw [isTwoPeriodicTreeSolution_def] at hz
  intro hsp
  rw [isPairSpinPeriodic_iff] at hsp
  obtain ⟨_, hper⟩ := hsp
  obtain ⟨m, rfl⟩ := hq_odd
  have hz_pos := hz.1
  let j : ℤ := (m : ℤ) + 1
  have hj_idx : 2 * j = 1 + ((2 * m + 1 : ℕ) : ℤ) := by
    dsimp [j]
    ring
  have hodd0 := (hz.2.2 0).2.1
  norm_num at hodd0
  have hevenj := (hz.2.2 j).2.2.2
  have hzt_eq : zt (2 * j) = zt 1 := by
    rw [hj_idx]
    exact (hper 1).2
  have hlam_eq : lam (2 * j) = lam 1 := by
    rw [hj_idx]
    exact hlam_per 1
  rw [hzt_eq, hlam_eq] at hevenj
  have hpow_eq :
      ((z 0 + z 1 + z 2) / (z (-1) + z 1)) ^ k =
        ((z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1)) ^ k :=
    mul_left_cancel₀ (ne_of_gt (hlam_pos 1)) (hodd0.symm.trans hevenj)
  have hden_pos : 0 < z (-1) + z 1 := add_pos (hz_pos (-1)) (hz_pos 1)
  have hnonneg1 : 0 ≤ (z 0 + z 1 + z 2) / (z (-1) + z 1) :=
    div_nonneg (add_nonneg (add_nonneg (le_of_lt (hz_pos _)) (le_of_lt (hz_pos _)))
      (le_of_lt (hz_pos _))) (le_of_lt hden_pos)
  have hnonneg2 : 0 ≤ (z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1) :=
    div_nonneg (add_nonneg (le_of_lt (hz_pos _)) (le_of_lt (hz_pos _))) (le_of_lt hden_pos)
  have hfrac_eq :
      (z 0 + z 1 + z 2) / (z (-1) + z 1) =
        (z (2 * j - 1) + z (2 * j + 1)) / (z (-1) + z 1) :=
    (pow_left_inj₀ hnonneg1 hnonneg2 (by omega)).1 hpow_eq
  have hnum_eq : z 0 + z 1 + z 2 = z (2 * j - 1) + z (2 * j + 1) :=
    (div_left_inj₀ (ne_of_gt hden_pos)).1 hfrac_eq
  have hshift1 : z (2 * j - 1) = z 0 := by
    have : 2 * j - 1 = 0 + ((2 * m + 1 : ℕ) : ℤ) := by dsimp [j]; ring
    rw [this]
    exact (hper 0).1
  have hshift2 : z (2 * j + 1) = z 2 := by
    have : 2 * j + 1 = 2 + ((2 * m + 1 : ℕ) : ℤ) := by dsimp [j]; ring
    rw [this]
    exact (hper 2).1
  rw [hshift1, hshift2] at hnum_eq
  have hz1_zero : z 1 = 0 := by linarith
  exact (ne_of_gt (hz_pos 1)) hz1_zero

/-- Counterexample for odd spin period $q = 1$ without assuming $\lambda_{i+q} = \lambda_i$: the
constant pair $(z_i, \widetilde{z}_i) = (1, 1)$ forms a normalized $2$-periodic tree boundary law
for $\lambda_{2i} = 1$, $\lambda_{2i+1} = (2/3)^k$, yet $\lambda_{0+1} \neq \lambda_0$ when
$k \ge 1$. -/
theorem odd_periodic_pair_counterexample (k : ℕ) (hk : 1 ≤ k) :
    let z : ℤ → ℝ := fun _ ↦ 1
    let zt : ℤ → ℝ := fun _ ↦ 1
    let lam : ℤ → ℝ := fun i ↦ if Even i then 1 else ((2 : ℝ) / 3) ^ k
    (∀ i : ℤ, 0 < lam i) ∧ IsTwoPeriodicTreeBoundaryLaw k lam z zt ∧
      IsPairSpinPeriodic 1 z zt ∧ lam (0 + 1) ≠ lam 0 := by
  intro z zt lam
  have hlam_pos : ∀ i : ℤ, 0 < lam i := by
    intro i
    dsimp [lam]
    split_ifs
    · exact zero_lt_one
    · positivity
  rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def, isPairSpinPeriodic_iff]
  refine ⟨hlam_pos, ⟨⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩, rfl, rfl, ?_⟩,
    ⟨Nat.one_pos, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_⟩
  · have hev : Even (2 * i) := even_two_mul i
    have hodd : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
    simp only [z, zt, lam, hev, hodd, ↓reduceIte]
    have h1 : (1 : ℝ) = ((2 : ℝ) / 3) ^ k * ((1 + 1 + 1) / (1 + 1)) ^ k := by
      have hbase : ((1 + 1 + 1 : ℝ) / (1 + 1)) = 3 / 2 := by norm_num
      rw [hbase, ← mul_pow]
      norm_num
    have h2 : (1 : ℝ) = 1 * ((1 + 1 : ℝ) / (1 + 1)) ^ k := by
      have hbase : ((1 + 1 : ℝ) / (1 + 1)) = 1 := by norm_num
      rw [hbase, one_pow, mul_one]
    exact ⟨h1, h1, h2, h2⟩
  · simp [lam]
  · have h1 : ¬ Even (1 : ℤ) := by decide
    have he0 : Even (0 : ℤ) := Even.zero
    simp only [zero_add, lam, h1, he0, ↓reduceIte]
    exact ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

/-- For an even-periodic normalized $2$-periodic tree boundary law, every activity $\lambda_i$
lies in $\{1, \lambda_1, \dots, \lambda_{q-1}\}$. -/
theorem IsTwoPeriodicTreeBoundaryLaw.activity_mem_range_of_even {k q : ℕ} {lam z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) (hq_pos : 0 < q) (hq_even : Even q)
    (hper : IsPairSpinPeriodic q z zt) (i : ℤ) :
    lam i ∈ Set.image (fun r : ℕ ↦ lam (r : ℤ)) (Finset.range q) := by
  rw [isTwoPeriodicTreeBoundaryLaw_def] at hz
  have hlam_per : ∀ j : ℤ, lam (j + q) = lam j :=
    hz.1.activity_periodic_of_even hq_even hper
  rw [periodic_eq_mod hlam_per i]
  have hmod_nonneg : 0 ≤ i % (q : ℤ) :=
    Int.emod_nonneg i (Nat.cast_ne_zero.2 (Nat.ne_of_gt hq_pos))
  have hmod_lt : i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos i (Nat.cast_pos.2 hq_pos)
  refine ⟨(i % (q : ℤ)).toNat, Finset.mem_coe.2 (Finset.mem_range.2 ?_), ?_⟩
  · exact (Int.toNat_lt hmod_nonneg).2 hmod_lt
  · exact congrArg lam (Int.toNat_of_nonneg hmod_nonneg)

/-- For a $2$-periodic normalized $2$-periodic tree boundary law, $\lambda_{2i} = 1$ and
$\lambda_{2i+1} = \lambda_1$ for all $i \in \mathbb{Z}$. -/
theorem IsTwoPeriodicTreeBoundaryLaw.two_periodic_activity_eq {k : ℕ} {lam z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) (hper : IsPairSpinPeriodic 2 z zt) (i : ℤ) :
    lam (2 * i) = 1 ∧ lam (2 * i + 1) = lam 1 := by
  rw [isTwoPeriodicTreeBoundaryLaw_def] at hz
  have hlam_per : ∀ j : ℤ, lam (j + (2 : ℕ)) = lam j :=
    hz.1.activity_periodic_of_even even_two hper
  refine ⟨?_, ?_⟩
  · have heq : 2 * i = 0 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hlam_per, hz.2.2.2]
  · have heq : 2 * i + 1 = 1 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hlam_per]

/-- Every $2$-periodic normalized $2$-periodic tree boundary law satisfies
$z_{2i} = \widetilde{z}_{2i} = 1$, $z_{2i+1} = z_1$, and
$\widetilde{z}_{2i+1} = \widetilde{z}_1$. -/
theorem IsTwoPeriodicTreeBoundaryLaw.two_periodic_form {k : ℕ} {lam z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) (hper : IsPairSpinPeriodic 2 z zt) (i : ℤ) :
    z (2 * i) = 1 ∧ z (2 * i + 1) = z 1 ∧ zt (2 * i) = 1 ∧ zt (2 * i + 1) = zt 1 := by
  rw [isTwoPeriodicTreeBoundaryLaw_def] at hz
  rw [isPairSpinPeriodic_iff] at hper
  have hper_z : ∀ j : ℤ, z (j + (2 : ℕ)) = z j := fun j ↦ (hper.2 j).1
  have hper_zt : ∀ j : ℤ, zt (j + (2 : ℕ)) = zt j := fun j ↦ (hper.2 j).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : 2 * i = 0 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z, hz.2.1]
  · have heq : 2 * i + 1 = 1 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z]
  · have heq : 2 * i = 0 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt, hz.2.2.1]
  · have heq : 2 * i + 1 = 1 + i * (2 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt]

/-- Every $4$-periodic normalized $2$-periodic tree boundary law satisfies
$z_{4i} = \widetilde{z}_{4i} = 1$, $z_{4i+1} = z_1$, $\widetilde{z}_{4i+1} = \widetilde{z}_1$,
$z_{4i+2} = \widetilde{z}_{4i+2} = \lambda_2$, $z_{4i+3} = z_3$, and
$\widetilde{z}_{4i+3} = \widetilde{z}_3$. -/
theorem IsTwoPeriodicTreeBoundaryLaw.four_periodic_form {k : ℕ} {lam z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) (hper : IsPairSpinPeriodic 4 z zt) (i : ℤ) :
    z (4 * i) = 1 ∧ z (4 * i + 1) = z 1 ∧ z (4 * i + 2) = lam 2 ∧ z (4 * i + 3) = z 3 ∧
      zt (4 * i) = 1 ∧ zt (4 * i + 1) = zt 1 ∧ zt (4 * i + 2) = lam 2 ∧
      zt (4 * i + 3) = zt 3 := by
  rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def] at hz
  rw [isPairSpinPeriodic_iff] at hper
  have hper_z : ∀ j : ℤ, z (j + (4 : ℕ)) = z j := fun j ↦ (hper.2 j).1
  have hper_zt : ∀ j : ℤ, zt (j + (4 : ℕ)) = zt j := fun j ↦ (hper.2 j).2
  have hz3_eq : z 3 = z (-1) := by
    have := hper_z (-1)
    norm_num at this
    exact this
  have hzt3_eq : zt 3 = zt (-1) := by
    have := hper_zt (-1)
    norm_num at this
    exact this
  have hz2_eq : z 2 = lam 2 := by
    have hev1 := (hz.1.2.2 1).2.2.1
    norm_num at hev1
    rw [hzt3_eq, add_comm (zt 1) (zt (-1)),
      div_self (ne_of_gt (add_pos (hz.1.2.1 (-1)) (hz.1.2.1 1))), one_pow, mul_one] at hev1
    exact hev1
  have hzt2_eq : zt 2 = lam 2 := by
    have hev1 := (hz.1.2.2 1).2.2.2
    norm_num at hev1
    rw [hz3_eq, add_comm (z 1) (z (-1)),
      div_self (ne_of_gt (add_pos (hz.1.1 (-1)) (hz.1.1 1))), one_pow, mul_one] at hev1
    exact hev1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : 4 * i = 0 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z, hz.2.1]
  · have heq : 4 * i + 1 = 1 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z]
  · have heq : 4 * i + 2 = 2 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z, hz2_eq]
  · have heq : 4 * i + 3 = 3 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_z]
  · have heq : 4 * i = 0 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt, hz.2.2.1]
  · have heq : 4 * i + 1 = 1 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt]
  · have heq : 4 * i + 2 = 2 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt, hzt2_eq]
  · have heq : 4 * i + 3 = 3 + i * (4 : ℕ) := by push_cast; ring
    rw [heq, periodic_add_mul_int hper_zt]

end Papers.arxiv_2307_03432

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09103.Algorithm

import Mathlib.Tactic.Linarith

/-!
# Monotonicity of Qin's States and Comparison with Euclidean Division

Formalization of Property 5 and the standard Euclidean division comparison of
Section 2 of Han Wu and Guangwu Xu, *Qin's Algorithm, Continued Fractions and 2-dimensional
Lattices* (`arXiv:2310.09103v3`).

## Main declarations

- **Property 5 (column monotonicity)**: `qinState_step_relations`, `qinState_monotone_pair`,
  `qinState_mono_le`.
- **Standard Euclidean division comparison**: `euclidPair`, `euclidRem`, `euclidQuot`,
  `exists_euclidRem_eq_one`, `euclidSteps`, `euclidSteps_spec`, `euclidSteps_pos`,
  `qinQuot_eq_euclidQuot`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 2:
- **Standard Euclidean division comparison** (Section 2.1, lines 298–356): `euclidPair`,
  `euclidRem`, `euclidQuot`, `euclidSteps`, `qinQuot_eq_euclidQuot`.
- **Property 5** (`\label{eq:2.3}`, lines 516–535): `qinState_step_relations`,
  `qinState_monotone_pair`, `qinState_mono_le`.

## Formalization notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Property 5: column monotonicity of Qin's states -/

/-- Property 5: at even steps `k < N`, row 1 stays fixed while row 2 strictly
advances (`x₂₁` strictly increases, `x₂₂` strictly decreases); at odd steps `k < N`, row 2 stays
fixed while row 1 strictly advances (`x₁₁` strictly increases, `x₁₂` strictly decreases). -/
theorem qinState_step_relations {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) :
    (Even k →
      qinState a m (k + 1) 0 0 = qinState a m k 0 0 ∧
      qinState a m (k + 1) 0 1 = qinState a m k 0 1 ∧
      qinState a m k 1 0 < qinState a m (k + 1) 1 0 ∧
      qinState a m (k + 1) 1 1 < qinState a m k 1 1) ∧
    (Odd k →
      qinState a m k 0 0 < qinState a m (k + 1) 0 0 ∧
      qinState a m (k + 1) 0 1 < qinState a m k 0 1 ∧
      qinState a m (k + 1) 1 0 = qinState a m k 1 0 ∧
      qinState a m (k + 1) 1 1 = qinState a m k 1 1) := by
  have hpos := qinState_pos_entries ha hm hcop hk.le
  have hq1 : 1 ≤ qinQuot a m (k + 1) := one_le_qinQuot ha hm hcop (Nat.succ_pos k) hk
  refine ⟨fun hk_e ↦ ?_, fun hk_o ↦ ?_⟩
  · obtain ⟨hq, hst⟩ := qinState_step_even_eq ha hm hcop hk hk_e
    have hdiv := (leastPosDiv_spec hpos.2.2.1 hpos.2.1).2.2
    rw [hst]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    refine ⟨trivial, trivial, by nlinarith [hpos.1], ?_⟩
    rw [hq] at hq1
    nlinarith [hpos.2.1]
  · obtain ⟨hq, hst⟩ := qinState_step_odd_eq ha hm hcop hk hk_o
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hk_o
    have hx21 := hpos.2.2.2 hk1
    have hdiv := (leastPosDiv_spec hpos.2.1 hpos.2.2.1).2.2
    rw [hst]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    refine ⟨by nlinarith, ?_, trivial, trivial⟩
    rw [hq] at hq1
    nlinarith [hpos.2.2.1]

/-- Property 5 (`\label{eq:2.3}`, paired equality/strict inequality form): for every even `2 * j`,
the left column satisfies `x₁₁^{(2j)} = x₁₁^{(2j+1)} < x₁₁^{(2j+2)}` and
`x₂₁^{(2j)} < x₂₁^{(2j+1)} = x₂₁^{(2j+2)}`, while the right column reverses the inequalities. -/
theorem qinState_monotone_pair {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (j : ℕ) :
    (2 * j + 1 ≤ qinSteps a m ha hm hcop →
      qinState a m (2 * j) 0 0 = qinState a m (2 * j + 1) 0 0 ∧
      qinState a m (2 * j) 0 1 = qinState a m (2 * j + 1) 0 1 ∧
      qinState a m (2 * j) 1 0 < qinState a m (2 * j + 1) 1 0 ∧
      qinState a m (2 * j + 1) 1 1 < qinState a m (2 * j) 1 1) ∧
    (2 * j + 2 ≤ qinSteps a m ha hm hcop →
      qinState a m (2 * j + 1) 0 0 < qinState a m (2 * j + 2) 0 0 ∧
      qinState a m (2 * j + 2) 0 1 < qinState a m (2 * j + 1) 0 1 ∧
      qinState a m (2 * j + 1) 1 0 = qinState a m (2 * j + 2) 1 0 ∧
      qinState a m (2 * j + 1) 1 1 = qinState a m (2 * j + 2) 1 1) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := (qinState_step_relations ha hm hcop (by omega : 2 * j < qinSteps a m ha hm hcop)).1
      ⟨j, by omega⟩
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2⟩
  · have h := (qinState_step_relations ha hm hcop
      (by omega : 2 * j + 1 < qinSteps a m ha hm hcop)).2 ⟨j, rfl⟩
    exact ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Monotonicity of `x₁₁`, `x₂₁` and antitonicity of `x₁₂`, `x₂₂` across `0 ≤ j ≤ k ≤ N`. -/
theorem qinState_mono_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinState a m j 0 0 ≤ qinState a m k 0 0 ∧
    qinState a m j 1 0 ≤ qinState a m k 1 0 ∧
    qinState a m k 0 1 ≤ qinState a m j 0 1 ∧
    qinState a m k 1 1 ≤ qinState a m j 1 1 := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have ih' := ih (by omega) (by omega)
      have hrel := qinState_step_relations ha hm hcop (by omega : k < qinSteps a m ha hm hcop)
      rcases Nat.even_or_odd k with hk_e | hk_o
      · obtain ⟨h11, h12, h21, h22⟩ := hrel.1 hk_e
        omega
      · obtain ⟨h11, h12, h21, h22⟩ := hrel.2 hk_o
        omega

/-! ### 2. Comparison with standard Euclidean division (`r_k`, `\bar q_k`) -/

/-- Standard Euclidean remainder pair `(r_{k-1}, r_k)` starting from `(m, a)` at `k = 0`. -/
def euclidPair (a m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, a)
  | k + 1 =>
    let p := euclidPair a m k
    if p.2 = 0 then p else (p.2, p.1 % p.2)

@[simp]
theorem euclidPair_zero (a m : ℕ) : euclidPair a m 0 = (m, a) := by rfl

/-- Recursive unfolding of `euclidPair` at `k + 1`. -/
theorem euclidPair_succ (a m k : ℕ) :
    euclidPair a m (k + 1) =
      if (euclidPair a m k).2 = 0 then euclidPair a m k
      else ((euclidPair a m k).2, (euclidPair a m k).1 % (euclidPair a m k).2) := by rfl

/-- Standard Euclidean remainder `r_k` (`r_0 = a`, `r_1 = m % a`, etc.). -/
def euclidRem (a m k : ℕ) : ℕ := (euclidPair a m k).2

/-- Definitional unfolding of `euclidRem`. -/
theorem euclidRem_def (a m k : ℕ) : euclidRem a m k = (euclidPair a m k).2 := by rfl

@[simp]
theorem euclidRem_zero (a m : ℕ) : euclidRem a m 0 = a := by rfl

/-- Standard Euclidean quotient $\bar q_k = \lfloor r_{k-2} / r_{k-1} \rfloor$ (`1 ≤ k`). -/
def euclidQuot (a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (euclidPair a m k).1 / (euclidPair a m k).2

@[simp]
theorem euclidQuot_zero (a m : ℕ) : euclidQuot a m 0 = 0 := by rfl

/-- Evaluation of `euclidQuot` at `k + 1`. -/
theorem euclidQuot_succ (a m k : ℕ) :
    euclidQuot a m (k + 1) = (euclidPair a m k).1 / (euclidPair a m k).2 := by rfl

private theorem coprime_euclidPair {a m : ℕ} (hcop : Nat.Coprime a m) (k : ℕ) :
    Nat.Coprime (euclidPair a m k).1 (euclidPair a m k).2 := by
  induction k with
  | zero => exact hcop.symm
  | succ k ih =>
    rw [euclidPair_succ]
    split_ifs
    · exact ih
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact Nat.coprime_iff_gcd_eq_one.mp ih.symm

/-- When `1 < euclidRem a m k`, `euclidPair` advances by standard remainder division. -/
theorem euclidPair_eq_of_one_lt_prev {a m k : ℕ} (hk : 1 < euclidRem a m k) :
    euclidPair a m (k + 1) =
      ((euclidPair a m k).2, (euclidPair a m k).1 % (euclidPair a m k).2) := by
  have hne : (euclidPair a m k).2 ≠ 0 := by rw [euclidRem_def] at hk; omega
  rw [euclidPair_succ, ite_eq_right hne]

private theorem qinState_right_eq_euclidPair {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    ∀ k : ℕ, 1 < euclidRem a m k →
      (Even k → qinState a m k 1 1 = (euclidPair a m k).1 ∧
        qinState a m k 0 1 = (euclidPair a m k).2) ∧
      (Odd k → qinState a m k 0 1 = (euclidPair a m k).1 ∧
        qinState a m k 1 1 = (euclidPair a m k).2) ∧
      k < qinSteps a m ha hm hcop ∧
      qinQuot a m (k + 1) = euclidQuot a m (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hkN : 0 < qinSteps a m ha hm hcop := qinSteps_pos ha hm hcop
    have hnd : ¬ a ∣ m := fun hd ↦ by
      have hg : a ∣ Nat.gcd a m := Nat.dvd_gcd dvd_rfl hd
      rw [hcop] at hg
      have : a = 1 := Nat.eq_one_of_dvd_one hg
      omega
    have hq1 : qinQuot a m 1 = euclidQuot a m 1 := by
      rw [(qinState_step_even_eq ha hm hcop hkN ⟨0, rfl⟩).1, qinState_zero, qinInit_01,
        qinInit_11, euclidQuot_succ, euclidPair_zero]
      exact leastPosQuot_eq_div_of_not_dvd (by omega) hnd
    exact ⟨fun _ ↦ ⟨by simp, by simp⟩, fun h ↦ absurd h Nat.not_odd_zero, hkN, hq1⟩
  | succ k ih =>
    intro hrem
    have hrem_prev : 1 < euclidRem a m k := by
      by_cases h0 : (euclidPair a m k).2 = 0
      · have hpair : euclidPair a m (k + 1) = euclidPair a m k := by
          rw [euclidPair_succ, ite_eq_left h0]
        simpa [euclidRem_def, hpair] using hrem
      · have hmod : (euclidPair a m k).1 % (euclidPair a m k).2 < (euclidPair a m k).2 :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
        have hlt : euclidRem a m (k + 1) < euclidRem a m k := by
          rw [euclidRem_def, euclidPair_succ, ite_eq_right h0, euclidRem_def]
          exact hmod
        omega
    obtain ⟨ih_e, ih_o, hkN, _⟩ := ih hrem_prev
    have hpos_k := qinState_pos_entries ha hm hcop hkN.le
    have hcop_k := qinState_coprime ha hm hcop hkN.le
    have hne1_prev : qinState a m k 0 1 ≠ 1 := qinState_x12_ne_one_of_lt ha hm hcop hkN
    have hstep_pair := euclidPair_eq_of_one_lt_prev hrem_prev
    have hcop_next := coprime_euclidPair hcop (k + 1)
    have hrem_gt1 : 1 < (euclidPair a m (k + 1)).2 := by simpa [euclidRem_def] using hrem
    have hnd_next : ¬ (euclidPair a m (k + 1)).2 ∣ (euclidPair a m (k + 1)).1 := fun hd ↦ by
      have hg : (euclidPair a m (k + 1)).2 ∣
          Nat.gcd (euclidPair a m (k + 1)).1 (euclidPair a m (k + 1)).2 :=
        Nat.dvd_gcd hd dvd_rfl
      rw [hcop_next] at hg
      have : (euclidPair a m (k + 1)).2 = 1 := Nat.eq_one_of_dvd_one hg
      omega
    have hmatch :
        (Even (k + 1) → qinState a m (k + 1) 1 1 = (euclidPair a m (k + 1)).1 ∧
          qinState a m (k + 1) 0 1 = (euclidPair a m (k + 1)).2) ∧
        (Odd (k + 1) → qinState a m (k + 1) 0 1 = (euclidPair a m (k + 1)).1 ∧
          qinState a m (k + 1) 1 1 = (euclidPair a m (k + 1)).2) := by
      rcases Nat.even_or_odd k with hk_e | hk_o
      · obtain ⟨hx22, hx12⟩ := ih_e hk_e
        obtain ⟨_, hst⟩ := qinState_step_even_eq ha hm hcop hkN hk_e
        have hnd_k : ¬ qinState a m k 0 1 ∣ qinState a m k 1 1 := fun hd ↦ by
          have hg := Nat.dvd_gcd dvd_rfl hd
          rw [hcop_k] at hg
          exact hne1_prev (Nat.eq_one_of_dvd_one hg)
        have hx22_next : qinState a m (k + 1) 1 1 = (euclidPair a m (k + 1)).2 := by
          rw [hst, mat2_11, leastPosRem_eq_mod_of_not_dvd hpos_k.2.1 hnd_k, hx22, hx12, hstep_pair]
        have hx12_next : qinState a m (k + 1) 0 1 = (euclidPair a m (k + 1)).1 := by
          rw [hst, mat2_01, hx12, hstep_pair]
        exact ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk_e.add_one),
          fun _ ↦ ⟨hx12_next, hx22_next⟩⟩
      · obtain ⟨hx12, hx22⟩ := ih_o hk_o
        obtain ⟨_, hst⟩ := qinState_step_odd_eq ha hm hcop hkN hk_o
        have hnd_k : ¬ qinState a m k 1 1 ∣ qinState a m k 0 1 := fun hd ↦ by
          have hg := Nat.dvd_gcd hd dvd_rfl
          rw [hcop_k] at hg
          have h2eq1 : (euclidPair a m k).2 = 1 := hx22 ▸ Nat.eq_one_of_dvd_one hg
          rw [euclidRem_def] at hrem_prev; omega
        have hx12_next : qinState a m (k + 1) 0 1 = (euclidPair a m (k + 1)).2 := by
          rw [hst, mat2_01, leastPosRem_eq_mod_of_not_dvd hpos_k.2.2.1 hnd_k, hx12, hx22,
            hstep_pair]
        have hx22_next : qinState a m (k + 1) 1 1 = (euclidPair a m (k + 1)).1 := by
          rw [hst, mat2_11, hx22, hstep_pair]
        exact ⟨fun _ ↦ ⟨hx22_next, hx12_next⟩,
          fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hk_o.add_one)⟩
    have hlt_N : k + 1 < qinSteps a m ha hm hcop := by
      by_contra hge
      have hfin_eq : k + 1 = qinSteps a m ha hm hcop := by omega
      have hx12_1 : qinState a m (k + 1) 0 1 = 1 :=
        hfin_eq ▸ qinState_final_x12 ha hm hcop
      have h_even := hfin_eq ▸ qinSteps_even ha hm hcop
      have h1_eq := (hmatch.1 h_even).2
      rw [hx12_1] at h1_eq
      omega
    have hq_eq : qinQuot a m (k + 2) = euclidQuot a m (k + 2) := by
      rw [euclidQuot_succ]
      rcases Nat.even_or_odd (k + 1) with hk1_e | hk1_o
      · obtain ⟨hx22, hx12⟩ := hmatch.1 hk1_e
        rw [(qinState_step_even_eq ha hm hcop hlt_N hk1_e).1, hx22, hx12]
        exact leastPosQuot_eq_div_of_not_dvd (by omega) hnd_next
      · obtain ⟨hx12, hx22⟩ := hmatch.2 hk1_o
        rw [(qinState_step_odd_eq ha hm hcop hlt_N hk1_o).1, hx12, hx22]
        exact leastPosQuot_eq_div_of_not_dvd (by omega) hnd_next
    exact ⟨hmatch.1, hmatch.2, hlt_N, hq_eq⟩

/-- For coprime `1 < a < m`, standard Euclidean division reaches remainder `1` at a unique minimal
step `n`. -/
theorem exists_euclidRem_eq_one {a m : ℕ} (ha : 1 < a) (hcop : Nat.Coprime a m) :
    ∃ n : ℕ, euclidRem a m n = 1 ∧ ∀ k < n, 1 < euclidRem a m k := by
  have hrec : ∀ s k : ℕ, euclidRem a m k = s → (∀ j < k, 1 < euclidRem a m j) →
      ∃ n : ℕ, k ≤ n ∧ euclidRem a m n = 1 ∧ ∀ j < n, 1 < euclidRem a m j := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro k hsk hlt
      rcases le_or_gt (euclidRem a m k) 1 with hle1 | hgt1
      · have hne0 : (euclidPair a m k).2 ≠ 0 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [euclidPair_zero]; omega
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
            have hprev : 1 < euclidRem a m k' := hlt k' (Nat.lt_succ_self k')
            have hpair := euclidPair_eq_of_one_lt_prev hprev
            intro hz
            rw [hpair] at hz
            have hd : (euclidPair a m k').2 ∣ (euclidPair a m k').1 := Nat.dvd_of_mod_eq_zero hz
            have hg : (euclidPair a m k').2 ∣
                Nat.gcd (euclidPair a m k').1 (euclidPair a m k').2 :=
              Nat.dvd_gcd hd dvd_rfl
            rw [coprime_euclidPair hcop k'] at hg
            have := Nat.eq_one_of_dvd_one hg
            rw [euclidRem_def] at hprev; omega
        have h1 : euclidRem a m k = 1 := by rw [euclidRem_def] at hle1 ⊢; omega
        exact ⟨k, le_rfl, h1, hlt⟩
      · have hpair := euclidPair_eq_of_one_lt_prev hgt1
        have hlt_s : euclidRem a m (k + 1) < s := by
          rw [← hsk, euclidRem_def, hpair]
          exact Nat.mod_lt _ (by rw [euclidRem_def] at hgt1; omega)
        have hlt_succ : ∀ j < k + 1, 1 < euclidRem a m j := fun j hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact hlt j hj'
          · exact hgt1
        obtain ⟨n, hle, hn1, hall⟩ := ihs _ hlt_s (k + 1) rfl hlt_succ
        exact ⟨n, le_trans (Nat.le_succ k) hle, hn1, hall⟩
  obtain ⟨n, -, hn1, hall⟩ := hrec (euclidRem a m 0) 0 rfl fun _ hj ↦ by omega
  exact ⟨n, hn1, hall⟩

/-- The first index `n` at which standard Euclidean division hits remainder `r_n = 1`. -/
noncomputable def euclidSteps (a m : ℕ) (ha : 1 < a) (hcop : Nat.Coprime a m) : ℕ :=
  Classical.choose (exists_euclidRem_eq_one ha hcop)

/-- Specification of `euclidSteps`: `r_n = 1` and `1 < r_k` for all `k < n`. -/
theorem euclidSteps_spec {a m : ℕ} (ha : 1 < a) (hcop : Nat.Coprime a m) :
    euclidRem a m (euclidSteps a m ha hcop) = 1 ∧
      ∀ k < euclidSteps a m ha hcop, 1 < euclidRem a m k :=
  Classical.choose_spec (exists_euclidRem_eq_one ha hcop)

/-- `1 ≤ euclidSteps a m ha hcop` since `r_0 = a > 1`. -/
theorem euclidSteps_pos {a m : ℕ} (ha : 1 < a) (hcop : Nat.Coprime a m) :
    1 ≤ euclidSteps a m ha hcop := by
  by_contra h0
  have hn0 : euclidSteps a m ha hcop = 0 := by omega
  have h1 := (euclidSteps_spec ha hcop).1
  rw [hn0, euclidRem_zero] at h1
  omega

/-- For all `1 ≤ k ≤ n` (where `n = euclidSteps a m ha hcop`), Qin's quotient `q_k` agrees with
the Euclidean quotient $\bar q_k$. Moreover, when `n` is even `N = n` and `x₂₂^{(N)} = r_{n-1} ≥ 2`,
and when `n` is odd `N = n + 1` with `x₂₂^{(N)} = 1` and `q_{n+1} = r_{n-1} - 1 = x₁₂^{(n)} - 1`. -/
theorem qinQuot_eq_euclidQuot {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    let n := euclidSteps a m ha hcop
    let N := qinSteps a m ha hm hcop
    (∀ k : ℕ, 1 ≤ k → k ≤ n → qinQuot a m k = euclidQuot a m k) ∧
    (Even n → N = n ∧ qinState a m n 0 1 = 1 ∧
      qinState a m n 1 1 = (euclidPair a m (n - 1)).2 ∧
      2 ≤ qinState a m n 1 1) ∧
    (Odd n → N = n + 1 ∧ qinState a m n 1 1 = 1 ∧
      qinState a m (n + 1) 1 1 = 1 ∧
      qinState a m n 0 1 = (euclidPair a m (n - 1)).2 ∧
      qinQuot a m (n + 1) = qinState a m n 0 1 - 1) := by
  dsimp only
  set n := euclidSteps a m ha hcop
  set N := qinSteps a m ha hm hcop
  obtain ⟨hrn, hr_lt⟩ := euclidSteps_spec ha hcop
  have hn_pos : 1 ≤ n := euclidSteps_pos ha hcop
  obtain ⟨m_n, hmn⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hm_eq : n - 1 = m_n := by omega
  have hr_prev : 1 < euclidRem a m m_n := hr_lt m_n (by omega)
  have hprev := qinState_right_eq_euclidPair ha hm hcop m_n hr_prev
  have hmN : m_n < N := hprev.2.2.1
  have hpos_m := qinState_pos_entries ha hm hcop hmN.le
  have hcop_m := qinState_coprime ha hm hcop hmN.le
  have hne1_m : qinState a m m_n 0 1 ≠ 1 := qinState_x12_ne_one_of_lt ha hm hcop hmN
  have hpair_n : euclidPair a m n =
      ((euclidPair a m m_n).2, (euclidPair a m m_n).1 % (euclidPair a m m_n).2) := by
    rw [hmn]; exact euclidPair_eq_of_one_lt_prev hr_prev
  have hq_le : ∀ k : ℕ, 1 ≤ k → k ≤ n → qinQuot a m k = euclidQuot a m k := by
    intro k hk1 hkn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    exact (qinState_right_eq_euclidPair ha hm hcop j (hr_lt j (by omega))).2.2.2
  refine ⟨hq_le, fun hn_e ↦ ?_, fun hn_o ↦ ?_⟩
  · have hm_o : Odd m_n := by obtain ⟨t, ht⟩ := hn_e; refine ⟨t - 1, ?_⟩; omega
    obtain ⟨hx12_m, hx22_m⟩ := hprev.2.1 hm_o
    obtain ⟨_, hst⟩ := qinState_step_odd_eq ha hm hcop hmN hm_o
    have hnd : ¬ qinState a m m_n 1 1 ∣ qinState a m m_n 0 1 := fun hd ↦ by
      have hg := Nat.dvd_gcd hd dvd_rfl
      rw [hcop_m] at hg
      have h2eq1 : (euclidPair a m m_n).2 = 1 := hx22_m ▸ Nat.eq_one_of_dvd_one hg
      rw [euclidRem_def] at hr_prev; omega
    have hx12_n : qinState a m n 0 1 = 1 := by
      rw [hmn, hst, mat2_01, leastPosRem_eq_mod_of_not_dvd hpos_m.2.2.1 hnd, hx12_m, hx22_m]
      have h1 : (euclidPair a m n).2 = 1 := hrn
      rwa [hpair_n] at h1
    have hx22_n : qinState a m n 1 1 = (euclidPair a m (n - 1)).2 := by
      rw [hmn, hst, mat2_11, hx22_m, Nat.add_sub_cancel]
    have hx22_ge2 : 2 ≤ qinState a m n 1 1 := by
      rw [hx22_n, hm_eq]; rw [euclidRem_def] at hr_prev; omega
    have hN_eq : N = n := by
      rcases lt_trichotomy n N with hlt | heq | hgt
      · exact absurd hx12_n (qinState_x12_ne_one_of_lt ha hm hcop hlt)
      · exact heq.symm
      · omega
    exact ⟨hN_eq, hx12_n, hx22_n, hx22_ge2⟩
  · have hm_e : Even m_n := by obtain ⟨t, ht⟩ := hn_o; exact ⟨t, by omega⟩
    obtain ⟨hx22_m, hx12_m⟩ := hprev.1 hm_e
    obtain ⟨_, hst⟩ := qinState_step_even_eq ha hm hcop hmN hm_e
    have hnd : ¬ qinState a m m_n 0 1 ∣ qinState a m m_n 1 1 := fun hd ↦ by
      have hg := Nat.dvd_gcd dvd_rfl hd
      rw [hcop_m] at hg
      exact hne1_m (Nat.eq_one_of_dvd_one hg)
    have hx22_n : qinState a m n 1 1 = 1 := by
      rw [hmn, hst, mat2_11, leastPosRem_eq_mod_of_not_dvd hpos_m.2.1 hnd, hx22_m, hx12_m]
      have h1 : (euclidPair a m n).2 = 1 := hrn
      rwa [hpair_n] at h1
    have hx12_n : qinState a m n 0 1 = (euclidPair a m (n - 1)).2 := by
      rw [hmn, hst, mat2_01, hx12_m, Nat.add_sub_cancel]
    have hn_lt_N : n < N := by
      by_contra hge
      have hnN : n = N := by omega
      have h_even : Even n := by rw [hnN]; exact qinSteps_even ha hm hcop
      exact absurd hn_o (Nat.not_odd_iff_even.mpr h_even)
    obtain ⟨hq_n1, hst_n⟩ := qinState_step_odd_eq ha hm hcop hn_lt_N hn_o
    have hq_val : qinQuot a m (n + 1) = qinState a m n 0 1 - 1 := by
      rw [hq_n1, leastPosQuot_def, hx22_n, Nat.div_one]
    have hx12_n1 : qinState a m (n + 1) 0 1 = 1 := by
      rw [hst_n, mat2_01, leastPosRem_def, leastPosQuot_def, hx22_n, Nat.div_one, mul_one]
      have := (qinState_pos_entries ha hm hcop hn_lt_N.le).2.1
      omega
    have hx22_n1 : qinState a m (n + 1) 1 1 = 1 := by
      rw [hst_n, mat2_11, hx22_n]
    have hN_eq : N = n + 1 := by
      rcases lt_trichotomy (n + 1) N with hlt | heq | hgt
      · exact absurd hx12_n1 (qinState_x12_ne_one_of_lt ha hm hcop hlt)
      · exact heq.symm
      · omega
    exact ⟨hN_eq, hx22_n, hx22_n1, hx12_n, hq_val⟩

end Papers.arxiv_2310_09103

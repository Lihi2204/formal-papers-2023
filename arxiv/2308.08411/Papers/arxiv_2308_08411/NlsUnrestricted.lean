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

public import Papers.arxiv_2308_08411.LatticeBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrestricted Schrödinger Sum-Phase Lattice Counting Estimate

Unrestricted version of Lemma 3.2(2) (`\label{counting:nls}`, `\eqref{counting:eq4}` part 2) of
Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`, removing the relative shift restriction $|a| \le C_a N$ for all $d \ge 2$.
-/

public section

namespace Papers.arxiv_2308_08411

private lemma circumradius_sq_identity {u₁ v₁ u₂ v₂ u₃ v₃ M : ℝ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 = M) (h2 : u₂ ^ 2 + v₂ ^ 2 = M) (h3 : u₃ ^ 2 + v₃ ^ 2 = M) :
    ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * ((u₂ - u₃) ^ 2 + (v₂ - v₃) ^ 2) *
        ((u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2) =
      4 * M * ((u₂ - u₁) * (v₃ - v₁) - (v₂ - v₁) * (u₃ - u₁)) ^ 2 := by
  set x₂ := u₂ - u₁; set y₂ := v₂ - v₁; set x₃ := u₃ - u₁; set y₃ := v₃ - v₁
  set A := x₂ ^ 2 + y₂ ^ 2; set B := x₃ ^ 2 + y₃ ^ 2
  set S := x₂ * x₃ + y₂ * y₃; set D := x₂ * y₃ - y₂ * x₃
  set L₂ := u₁ * x₂ + v₁ * y₂; set L₃ := u₁ * x₃ + v₁ * y₃
  have hL2 : 2 * L₂ = -A := by linear_combination h2 - h1
  have hL3 : 2 * L₃ = -B := by linear_combination h3 - h1
  have hlag : 4 * (u₁ ^ 2 + v₁ ^ 2) * D ^ 2 =
      (2 * L₂) ^ 2 * B + (2 * L₃) ^ 2 * A - 2 * (2 * L₂) * (2 * L₃) * S := by ring
  rw [h1, hL2, hL3] at hlag
  calc ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * ((u₂ - u₃) ^ 2 + (v₂ - v₃) ^ 2) *
          ((u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2)
      = A * B * (A + B - 2 * S) := by ring
    _ = 4 * M * D ^ 2 := by linear_combination -hlag
    _ = 4 * M * ((u₂ - u₁) * (v₃ - v₁) - (v₂ - v₁) * (u₃ - u₁)) ^ 2 := by ring

private lemma card_circle_box_le_two {B : ℕ} {N : ℝ} (hN : 1 ≤ N) {c₁ c₂ M₀ : ℤ}
    (hc₁ : 250 * N ^ 3 < |(c₁ : ℝ)|) :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun p ↦
      |(p.1 : ℝ)| ≤ 2 * N ∧ |(p.2 : ℝ)| ≤ 2 * N ∧
        (2 * p.1 + c₁) ^ 2 + (2 * p.2 + c₂) ^ 2 = M₀)).card ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp₁₂, hp₁₃, hp₂₃⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hx₁, hy₁, hm₁⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hx₂, hy₂, hm₂⟩
  rcases Finset.mem_filter.mp hp₃ with ⟨_, hx₃, hy₃, hm₃⟩
  let u₁ : ℝ := 2 * p₁.1 + c₁; let v₁ : ℝ := 2 * p₁.2 + c₂
  let u₂ : ℝ := 2 * p₂.1 + c₁; let v₂ : ℝ := 2 * p₂.2 + c₂
  let u₃ : ℝ := 2 * p₃.1 + c₁; let v₃ : ℝ := 2 * p₃.2 + c₂
  have hu₁ : u₁ ^ 2 + v₁ ^ 2 = M₀ := by dsimp [u₁, v₁]; exact_mod_cast hm₁
  have hu₂ : u₂ ^ 2 + v₂ ^ 2 = M₀ := by dsimp [u₂, v₂]; exact_mod_cast hm₂
  have hu₃ : u₃ ^ 2 + v₃ ^ 2 = M₀ := by dsimp [u₃, v₃]; exact_mod_cast hm₃
  have hid := circumradius_sq_identity hu₁ hu₂ hu₃
  let detInt : ℤ := (p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)
  have hdet_cast : (u₂ - u₁) * (v₃ - v₁) - (v₂ - v₁) * (u₃ - u₁) = 4 * (detInt : ℝ) := by
    push_cast [u₁, v₁, u₂, v₂, u₃, v₃, detInt]; ring
  have eq_of_sq : ∀ {a b c d : ℤ}, ((2 * (a : ℝ) + c₁) - (2 * (b : ℝ) + c₁)) ^ 2 +
      ((2 * (c : ℝ) + c₂) - (2 * (d : ℝ) + c₂)) ^ 2 = 0 → (a, c) = (b, d) := fun {a b c d} hsq ↦ by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
    rw [sq_eq_zero_iff] at h1 h2
    exact Prod.ext (by exact_mod_cast (by linarith only [h1] : (a : ℝ) = b))
      (by exact_mod_cast (by linarith only [h2] : (c : ℝ) = d))
  by_cases hdet : detInt = 0
  · have hzero : ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * ((u₂ - u₃) ^ 2 + (v₂ - v₃) ^ 2) *
        ((u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2) = 0 := by rw [hid, hdet_cast, hdet]; simp
    rcases mul_eq_zero.mp hzero with h12 | h31
    · rcases mul_eq_zero.mp h12 with h12' | h23'
      · exact hp₁₂ (eq_of_sq h12')
      · exact hp₂₃ (eq_of_sq h23')
    · exact hp₁₃ (eq_of_sq h31).symm
  · have hdet_sq : (1 : ℝ) ≤ (detInt : ℝ) ^ 2 := by
      have h1r : (1 : ℝ) ≤ |(detInt : ℝ)| := by exact_mod_cast Int.one_le_abs hdet
      simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) h1r 2
    have hN3 : N ≤ N ^ 3 := le_self_pow₀ hN (by omega)
    have hu1_abs : 246 * N ^ 3 ≤ |u₁| := by
      have htri : |(c₁ : ℝ)| ≤ |u₁| + |2 * (p₁.1 : ℝ)| := by
        rw [show (c₁ : ℝ) = u₁ - 2 * (p₁.1 : ℝ) by dsimp [u₁]; ring]
        exact (abs_sub_le u₁ 0 (2 * (p₁.1 : ℝ))).trans_eq (by simp)
      have h2x : |2 * (p₁.1 : ℝ)| ≤ 4 * N := by rw [abs_mul, Nat.abs_ofNat]; linarith only [hx₁]
      linarith only [hc₁, hN3, htri, h2x]
    have hM0_lb : 60516 * N ^ 6 ≤ (M₀ : ℝ) := by
      have hsq : (246 * N ^ 3) ^ 2 ≤ u₁ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hu1_abs 2
      linarith only [hsq, hu₁, sq_nonneg v₁]
    have hposM : (0 : ℝ) ≤ (M₀ : ℝ) := by linarith only [hM0_lb, show (0 : ℝ) ≤ N ^ 6 by positivity]
    have hrhs_lb : 3873024 * N ^ 6 ≤
        4 * (M₀ : ℝ) * ((u₂ - u₁) * (v₃ - v₁) - (v₂ - v₁) * (u₃ - u₁)) ^ 2 := by
      rw [hdet_cast]
      calc 3873024 * N ^ 6 = 4 * (60516 * N ^ 6) * (16 * 1) := by ring
        _ ≤ 4 * (M₀ : ℝ) * (16 * (detInt : ℝ) ^ 2) := by gcongr
        _ = 4 * (M₀ : ℝ) * (4 * (detInt : ℝ)) ^ 2 := by ring
    have hdiff : ∀ {a b : ℤ} (c : ℝ), |(a : ℝ)| ≤ 2 * N → |(b : ℝ)| ≤ 2 * N →
        ((2 * (a : ℝ) + c) - (2 * (b : ℝ) + c)) ^ 2 ≤ 64 * N ^ 2 := by
      intro a b c ha hb
      have habs : |(2 * (a : ℝ) + c) - (2 * (b : ℝ) + c)| ≤ 8 * N := by
        rw [show (2 * (a : ℝ) + c) - (2 * (b : ℝ) + c) = 2 * ((a : ℝ) - b) by ring,
          abs_mul, Nat.abs_ofNat]
        linarith only [abs_sub (a : ℝ) (b : ℝ), ha, hb]
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    have hc12 : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 ≤ 128 * N ^ 2 := by
      linarith only [hdiff (c₁ : ℝ) hx₁ hx₂, hdiff (c₂ : ℝ) hy₁ hy₂]
    have hc23 : (u₂ - u₃) ^ 2 + (v₂ - v₃) ^ 2 ≤ 128 * N ^ 2 := by
      linarith only [hdiff (c₁ : ℝ) hx₂ hx₃, hdiff (c₂ : ℝ) hy₂ hy₃]
    have hc31 : (u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2 ≤ 128 * N ^ 2 := by
      linarith only [hdiff (c₁ : ℝ) hx₃ hx₁, hdiff (c₂ : ℝ) hy₃ hy₁]
    have hlhs_ub : ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * ((u₂ - u₃) ^ 2 + (v₂ - v₃) ^ 2) *
        ((u₃ - u₁) ^ 2 + (v₃ - v₁) ^ 2) ≤ 2097152 * N ^ 6 :=
      (by gcongr : _ ≤ (128 * N ^ 2) * (128 * N ^ 2) * (128 * N ^ 2)).trans_eq (by ring)
    linarith only [hrhs_lb.trans (hid.symm.trans_le hlhs_ub), show 0 < N ^ 6 by positivity]

private lemma pairBox_card_le {Mnat : ℕ} {Cδ R ε N : ℝ} (hN : 1 ≤ N) (hε : 0 < ε)
    (hCδ : 0 < Cδ) (hR : 0 < R)
    (hdiv : ∀ M : ℕ, 1 ≤ M → ((M.divisors.card : ℝ)) ≤ Cδ * (M : ℝ) ^ (ε / 12))
    (hM_le : (Mnat : ℝ) ≤ R * N ^ 6) :
    (((Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ) ×ˢ
        Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ)).filter
      fun q ↦ q.1 ^ 2 + q.2 ^ 2 = (Mnat : ℤ)).card : ℝ) ≤
      max 1 (4 * Cδ ^ 2 * R ^ (ε / 6)) * N ^ ε := by
  classical
  let pairBox := (Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ) ×ˢ
    Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ)).filter fun q ↦ q.1 ^ 2 + q.2 ^ 2 = (Mnat : ℤ)
  by_cases hM0 : Mnat = 0
  · have hsub0 : pairBox ⊆ {(0, 0)} := fun q hq ↦ by
      have hq_eq : q.1 ^ 2 + q.2 ^ 2 = 0 := by simpa [hM0] using (Finset.mem_filter.mp hq).2
      obtain ⟨hq1, hq2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hq_eq
      simp only [sq_eq_zero_iff] at hq1 hq2
      rw [Finset.mem_singleton]; exact Prod.ext hq1 hq2
    have hcard1 : (pairBox.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub0).trans (by simp)
    calc (pairBox.card : ℝ) ≤ 1 * 1 := by linarith only [hcard1]
      _ ≤ max 1 (4 * Cδ ^ 2 * R ^ (ε / 6)) * N ^ ε :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hN hε.le) zero_le_one (by positivity)
  · have hMpos : 1 ≤ Mnat := Nat.pos_of_ne_zero hM0
    have hbox_div : (pairBox.card : ℝ) ≤ 4 * ((Mnat.divisors.card : ℝ)) ^ 2 := by
      exact_mod_cast card_sq_add_sq_eq_le hMpos
    have hrpow_step : ((Mnat : ℝ) ^ (ε / 12)) ^ 2 ≤ R ^ (ε / 6) * N ^ ε := by
      rw [← Real.rpow_natCast ((Mnat : ℝ) ^ (ε / 12)) 2, ← Real.rpow_mul (Nat.cast_nonneg Mnat),
        show ε / 12 * (2 : ℕ) = ε / 6 by push_cast; ring]
      refine (Real.rpow_le_rpow (Nat.cast_nonneg Mnat) hM_le (by linarith)).trans ?_
      rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_natCast N 6,
        ← Real.rpow_mul (by linarith), show (6 : ℕ) * (ε / 6) = ε by push_cast; ring]
    calc (pairBox.card : ℝ) ≤ 4 * ((Mnat.divisors.card : ℝ)) ^ 2 := hbox_div
      _ ≤ 4 * (Cδ * (Mnat : ℝ) ^ (ε / 12)) ^ 2 := by gcongr; exact hdiv Mnat hMpos
      _ ≤ 4 * Cδ ^ 2 * (R ^ (ε / 6) * N ^ ε) := by rw [mul_pow, mul_assoc]; gcongr
      _ ≤ max 1 (4 * Cδ ^ 2 * R ^ (ε / 6)) * N ^ ε := by
          rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- Unrestricted Lemma 3.2(2) (`\label{counting:nls}`, `\eqref{counting:eq4}` part 2): for every
dimension $d \ge 2$ and every $\varepsilon > 0$, there exists $C > 0$ such that for all $N \ge 1$,
all frequency shifts $a \in \mathbb{Z}^d$ (without size restriction), and all $m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ \big||a + n|^2 + |n|^2 - m\big| \le 1\}
  \le C N^{d - 2 + \varepsilon}.$$ -/
theorem nls_counting_sum_unrestricted {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ,
      ∀ m : ℤ, (nlsSumCount d N a m : ℝ) ≤ C * N ^ ((d : ℝ) - 2 + ε) := by
  classical
  obtain ⟨Cδ, hCδ_pos, hdiv_bound⟩ := nat_divisors_card_le_rpow (show 0 < ε / 12 by linarith)
  let K : ℝ := 4 + 250 * Real.sqrt (d : ℝ); let R : ℝ := 2 * K ^ 2
  have hR_pos : 0 < R := by positivity
  let C_pair : ℝ := max 1 (4 * Cδ ^ 2 * R ^ (ε / 6))
  let C_small : ℝ := 5 * (7 : ℝ) ^ (d - 2) * C_pair; let C_large : ℝ := 10 * (7 : ℝ) ^ (d - 2)
  refine ⟨max C_small C_large, by positivity, fun N hN a m ↦ ?_⟩
  let S := (dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1
  let B := Nat.ceil (2 * N)
  have hnorm_sum : ∀ n : Fin d → ℤ, ‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 =
      ((∑ i : Fin d, ((a i + n i) ^ 2 + n i ^ 2) : ℤ) : ℝ) := fun n ↦ by
    simp only [norm_toEuclid_sq, Pi.add_apply, Int.cast_sum, Int.cast_add, Int.cast_pow]
    rw [← Finset.sum_add_distrib]
  have hcoord : ∀ n ∈ dyadicShell d N, ∀ i : Fin d, |(n i : ℝ)| ≤ 2 * N := fun n hn i ↦
    le_trans (by simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) i)
      (mem_dyadicShell_iff.mp hn).2
  have hsplit2 : ∀ {i₀ i₁ : Fin d}, i₁ ≠ i₀ → ∀ f : Fin d → ℤ,
      (∑ i : Fin d, f i) = f i₀ + f i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i := by
    intro i₀ i₁ hne f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) f
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
    ring
  let RestIdx := fun (i₀ i₁ : Fin d) ↦ {j : Fin d // j ≠ i₀ ∧ j ≠ i₁}
  let restProj : ∀ (i₀ i₁ : Fin d), (Fin d → ℤ) → (RestIdx i₀ i₁ → ℤ) := fun _ _ n j ↦ n j.1
  let restCube : ∀ (i₀ i₁ : Fin d), Finset (RestIdx i₀ i₁ → ℤ) := fun _ _ ↦
    Fintype.piFinset fun _ ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hrest_card : ∀ {i₀ i₁ : Fin d}, i₁ ≠ i₀ →
      ((restCube i₀ i₁).card : ℝ) ≤ (7 * N) ^ (d - 2) := by
    intro i₀ i₁ hne
    have hcard_idx : Fintype.card (RestIdx i₀ i₁) = d - 2 := by
      rw [Fintype.card_of_subtype ((Finset.univ.erase i₀).erase i₁) fun _ ↦ by
        simp [Finset.mem_erase, and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    have hcard_nat : (restCube i₀ i₁).card = (2 * B + 1) ^ (d - 2) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_idx, Int.card_Icc]
      congr 1; omega
    have hceil : (B : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    rw [hcard_nat]; push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) (d - 2)
  have hN3 : N ≤ N ^ 3 := le_self_pow₀ hN (by omega)
  have hpair_ext : ∀ {i₀ i₁ : Fin d} {n₁ n₂ : Fin d → ℤ},
      n₁ i₀ = n₂ i₀ → n₁ i₁ = n₂ i₁ → restProj i₀ i₁ n₁ = restProj i₀ i₁ n₂ → n₁ = n₂ :=
    fun {i₀ i₁ n₁ n₂} h0 h1 hreq ↦ funext fun j ↦ by
      rcases eq_or_ne j i₀ with rfl | hj0; · exact h0
      rcases eq_or_ne j i₁ with rfl | hj1; · exact h1
      exact congrFun hreq ⟨j, ⟨hj0, hj1⟩⟩
  have hrem_eq : ∀ {i₀ i₁ : Fin d} {n₁ n₂ : Fin d → ℤ} (f : Fin d → ℤ → ℤ),
      restProj i₀ i₁ n₁ = restProj i₀ i₁ n₂ →
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i (n₁ i) =
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i (n₂ i) :=
    fun {i₀ i₁ n₁ n₂} f hreq ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [show n₁ j = n₂ j from congrFun hreq
        ⟨j, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1⟩⟩]
  have hrpow_combine : N ^ (d - 2) * N ^ ε = N ^ ((d : ℝ) - 2 + ε) := by
    rw [← Real.rpow_natCast N (d - 2), ← Real.rpow_add (by linarith), Nat.cast_sub hd]
    push_cast; ring_nf
  by_cases ha : ‖toEuclid a‖ ≤ 250 * Real.sqrt (d : ℝ) * N ^ 3
  · let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
    have hi_ne : i1 ≠ i0 := Fin.ne_of_val_ne (by simp [i1, i0])
    let wMap : (Fin d → ℤ) → (Fin d → ℤ) := fun n i ↦ 2 * n i + a i
    let normSqInt : (Fin d → ℤ) → ℤ := fun v ↦ ∑ i : Fin d, v i ^ 2
    let Mset := Finset.Icc (2 * m - normSqInt a - 2) (2 * m - normSqInt a + 2)
    let tag : (Fin d → ℤ) → ℤ × (RestIdx i0 i1 → ℤ) :=
      fun n ↦ (normSqInt (wMap n), restProj i0 i1 n)
    have himg_tag : S.image tag ⊆ Mset ×ˢ restCube i0 i1 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hn_shell, hcond⟩
      rw [hnorm_sum] at hcond
      have hint : |∑ i : Fin d, ((a i + n i) ^ 2 + n i ^ 2) - m| ≤ 1 := by exact_mod_cast hcond
      have h2 : 2 * ∑ i : Fin d, ((a i + n i) ^ 2 + n i ^ 2) =
          normSqInt (wMap n) + normSqInt a := by
        simp only [normSqInt, wMap, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [abs_le] at hint
      have hM_mem : normSqInt (wMap n) ∈ Mset := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.mem_product.mpr ⟨hM_mem, Fintype.mem_piFinset.mpr fun j ↦
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn_shell).1 j.1⟩
    have hfiber_tag : ∀ p ∈ S.image tag,
        ((S.filter fun n ↦ tag n = p).card : ℝ) ≤ C_pair * N ^ ε := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨n₀, hn₀, rfl⟩
      have hn₀_shell := (Finset.mem_filter.mp hn₀).1
      let M' : ℤ := normSqInt (wMap n₀) - ∑ i ∈ (Finset.univ.erase i0).erase i1, wMap n₀ i ^ 2
      have hM'_eq : M' = wMap n₀ i0 ^ 2 + wMap n₀ i1 ^ 2 := by
        have hs0 := hsplit2 hi_ne (fun i ↦ wMap n₀ i ^ 2); dsimp [M', normSqInt]; linarith
      have hM'_nonneg : 0 ≤ M' := hM'_eq ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hw_ub : ∀ i : Fin d, (wMap n₀ i : ℝ) ^ 2 ≤ K ^ 2 * N ^ 6 := fun i ↦ by
        have hni := hcoord n₀ hn₀_shell i
        have hai : |(a i : ℝ)| ≤ ‖toEuclid a‖ := by
          simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid a) i
        have htri : |2 * (n₀ i : ℝ) + (a i : ℝ)| ≤ 2 * |(n₀ i : ℝ)| + |(a i : ℝ)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, Nat.abs_ofNat])
        have habs : |(wMap n₀ i : ℝ)| ≤ K * N ^ 3 := by push_cast [wMap]; dsimp [K]; linarith
        rw [← sq_abs (wMap n₀ i : ℝ)]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
      have hM'_le : (M' : ℝ) ≤ R * N ^ 6 :=
        (show (M' : ℝ) = (wMap n₀ i0 : ℝ) ^ 2 + (wMap n₀ i1 : ℝ) ^ 2 by
          exact_mod_cast hM'_eq).trans_le (by dsimp [R]; linarith [hw_ub i0, hw_ub i1])
      let Mnat : ℕ := Int.toNat M'
      have hMnat_cast : (Mnat : ℤ) = M' := Int.toNat_of_nonneg hM'_nonneg
      let pairEmb : (Fin d → ℤ) → ℤ × ℤ := fun n ↦ (wMap n i0, wMap n i1)
      have hpair_inj : Set.InjOn pairEmb (S.filter fun n ↦ tag n = tag n₀) :=
        fun n₁ hn₁ n₂ hn₂ hpeq ↦
          have h0 : 2 * n₁ i0 + a i0 = 2 * n₂ i0 + a i0 := (Prod.mk.inj hpeq).1
          have h1 : 2 * n₁ i1 + a i1 = 2 * n₂ i1 + a i1 := (Prod.mk.inj hpeq).2
          hpair_ext (by omega) (by omega) (Prod.mk.inj ((Finset.mem_filter.mp hn₁).2.trans
            (Finset.mem_filter.mp hn₂).2.symm)).2
      let pairBox := (Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ) ×ˢ
        Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ)).filter fun q ↦ q.1 ^ 2 + q.2 ^ 2 = (Mnat : ℤ)
      have hpair_sub : (S.filter fun n ↦ tag n = tag n₀).image pairEmb ⊆ pairBox := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
        have htn : tag n = tag n₀ := (Finset.mem_filter.mp hn).2
        have hnorm_eq : normSqInt (wMap n) = normSqInt (wMap n₀) := (Prod.mk.inj htn).1
        have hrest_w := hrem_eq (fun i x ↦ (2 * x + a i) ^ 2) (Prod.mk.inj htn).2
        have hs_n := hsplit2 hi_ne (fun i ↦ wMap n i ^ 2)
        have hq_eq : wMap n i0 ^ 2 + wMap n i1 ^ 2 = (Mnat : ℤ) := by
          rw [hMnat_cast]; dsimp [M', normSqInt, wMap] at hnorm_eq hrest_w ⊢; linarith
        have hxy_le : ∀ x y : ℤ, x ^ 2 + y ^ 2 = (Mnat : ℤ) →
            -(Mnat : ℤ) ≤ x ∧ x ≤ (Mnat : ℤ) := fun x y hxy ↦ by
          have hsq : |x| ^ 2 ≤ (Mnat : ℤ) := by rw [sq_abs]; linarith only [hxy, sq_nonneg y]
          by_cases hx0 : x = 0; · exact abs_le.mp (by simp [hx0])
          exact abs_le.mp (((le_mul_of_one_le_right (abs_nonneg x)
            (Int.one_le_abs hx0)).trans_eq (sq |x|).symm).trans hsq)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (hxy_le (wMap n i0) (wMap n i1) hq_eq),
            Finset.mem_Icc.mpr (hxy_le (wMap n i1) (wMap n i0) (by linarith))⟩, hq_eq⟩
      have hfiber_le : (S.filter fun n ↦ tag n = tag n₀).card ≤ pairBox.card :=
        (Finset.card_image_of_injOn hpair_inj).symm ▸ Finset.card_le_card hpair_sub
      exact (Nat.cast_le.mpr hfiber_le).trans (pairBox_card_le hN hε hCδ_pos hR_pos hdiv_bound
        (by simpa using (show ((Mnat : ℤ) : ℝ) ≤ R * N ^ 6 from hMnat_cast ▸ hM'_le)))
    have hM5 : (Mset.card : ℝ) ≤ 5 := by exact_mod_cast (by simp [Mset]; omega : Mset.card ≤ 5)
    have hdecomp : (S.card : ℝ) ≤ ((S.image tag).card : ℝ) * (C_pair * N ^ ε) := by
      rw [Finset.card_eq_sum_card_image tag S, Nat.cast_sum]
      exact (Finset.sum_le_sum hfiber_tag).trans_eq (by simp)
    have htag_card : ((S.image tag).card : ℝ) ≤ 5 * (7 * N) ^ (d - 2) :=
      (show ((S.image tag).card : ℝ) ≤ (Mset.card : ℝ) * ((restCube i0 i1).card : ℝ) by
        exact_mod_cast (Finset.card_le_card himg_tag).trans_eq (Finset.card_product Mset _)).trans
        (mul_le_mul hM5 (hrest_card hi_ne) (Nat.cast_nonneg _) (by norm_num))
    calc (nlsSumCount d N a m : ℝ) ≤ ((S.image tag).card : ℝ) * (C_pair * N ^ ε) := hdecomp
      _ ≤ (5 * (7 * N) ^ (d - 2)) * (C_pair * N ^ ε) :=
            mul_le_mul_of_nonneg_right htag_card (by positivity)
      _ ≤ max C_small C_large * N ^ ((d : ℝ) - 2 + ε) := by
            rw [mul_pow, show 5 * ((7 : ℝ) ^ (d - 2) * N ^ (d - 2)) * (C_pair * N ^ ε) =
              C_small * (N ^ (d - 2) * N ^ ε) by dsimp [C_small]; ring, hrpow_combine]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ha
    have ⟨i₀, ha_i₀⟩ : ∃ i₀ : Fin d, 250 * N ^ 3 < |(a i₀ : ℝ)| := by
      by_contra hno; push Not at hno
      have hsq_sum : ‖toEuclid a‖ ^ 2 ≤ (250 * Real.sqrt (d : ℝ) * N ^ 3) ^ 2 := by
        rw [norm_toEuclid_sq]
        calc ∑ i : Fin d, (a i : ℝ) ^ 2
            ≤ ∑ _i : Fin d, (250 * N ^ 3) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs (a i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hno i) 2
          _ = (Real.sqrt (d : ℝ)) ^ 2 * (250 * N ^ 3) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Real.sq_sqrt (Nat.cast_nonneg d)]
          _ = (250 * Real.sqrt (d : ℝ) * N ^ 3) ^ 2 := by ring
      exact ha.not_ge (le_of_sq_le_sq hsq_sum (by positivity))
    obtain ⟨i₁, hi_ne⟩ : ∃ i₁ : Fin d, i₁ ≠ i₀ :=
      if h0 : i₀.1 = 0 then ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp [h0])⟩
      else ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (Ne.symm h0)⟩
    have himg_sub : S.image (restProj i₀ i₁) ⊆ restCube i₀ i₁ := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      exact Fintype.mem_piFinset.mpr fun j ↦
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1 j.1
    have hfiber : ∀ y ∈ S.image (restProj i₀ i₁),
        (S.filter fun n ↦ restProj i₀ i₁ n = y).card ≤ 10 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨n₀, _, rfl⟩
      let pairEmb : (Fin d → ℤ) → ℤ × ℤ := fun n ↦ (n i₀, n i₁)
      have hpair_inj : Set.InjOn pairEmb (S.filter fun n ↦ restProj i₀ i₁ n = restProj i₀ i₁ n₀) :=
        fun _ hn₁ _ hn₂ hpeq ↦ hpair_ext (Prod.mk.inj hpeq).1 (Prod.mk.inj hpeq).2
          ((Finset.mem_filter.mp hn₁).2.trans (Finset.mem_filter.mp hn₂).2.symm)
      let R₀ : ℤ := ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ((a i + n₀ i) ^ 2 + (n₀ i) ^ 2)
      let M₀_base : ℤ := 2 * m - (a i₀ ^ 2 + a i₁ ^ 2 + 2 * R₀)
      let Mset := Finset.Icc (M₀_base - 2) (M₀_base + 2)
      let circleBox : ℤ → Finset (ℤ × ℤ) := fun M₀ ↦
        (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun p ↦
          |(p.1 : ℝ)| ≤ 2 * N ∧ |(p.2 : ℝ)| ≤ 2 * N ∧
            (2 * p.1 + a i₀) ^ 2 + (2 * p.2 + a i₁) ^ 2 = M₀
      have hsub_union : (S.filter fun n ↦ restProj i₀ i₁ n = restProj i₀ i₁ n₀).image pairEmb ⊆
          Mset.biUnion circleBox := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hnS, hproj⟩
        rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hcond⟩
        have hn_cube : n ∈ latticeCube d B := (Finset.mem_filter.mp hn_shell).1
        have hint : |∑ i : Fin d, ((a i + n i) ^ 2 + n i ^ 2) - m| ≤ 1 := by
          rw [hnorm_sum] at hcond; exact_mod_cast hcond
        have hrem := hrem_eq (fun i x ↦ (a i + x) ^ 2 + x ^ 2) hproj
        have hsplit := hsplit2 hi_ne (fun i ↦ (a i + n i) ^ 2 + (n i) ^ 2)
        have h2 : 2 * ∑ i : Fin d, ((a i + n i) ^ 2 + (n i) ^ 2) =
            (2 * n i₀ + a i₀) ^ 2 + (2 * n i₁ + a i₁) ^ 2 + (a i₀ ^ 2 + a i₁ ^ 2 + 2 * R₀) := by
          dsimp [R₀] at hrem ⊢; rw [hsplit, hrem]; ring
        rw [abs_le] at hint
        exact Finset.mem_biUnion.mpr ⟨(2 * n i₀ + a i₀) ^ 2 + (2 * n i₁ + a i₁) ^ 2,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp hn_cube i₀, Fintype.mem_piFinset.mp hn_cube i₁⟩,
            hcoord n hn_shell i₀, hcoord n hn_shell i₁, rfl⟩⟩
      have hM5 : Mset.card ≤ 5 := by simp [Mset]; omega
      calc (S.filter fun n ↦ restProj i₀ i₁ n = restProj i₀ i₁ n₀).card
          = ((S.filter fun n ↦ restProj i₀ i₁ n = restProj i₀ i₁ n₀).image pairEmb).card :=
              (Finset.card_image_of_injOn hpair_inj).symm
        _ ≤ ∑ M₀ ∈ Mset, (circleBox M₀).card :=
              (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
        _ ≤ ∑ _M₀ ∈ Mset, 2 := Finset.sum_le_sum fun M₀ _ ↦ card_circle_box_le_two hN ha_i₀
        _ ≤ 10 := by simp; omega
    have hcard_S_real : (S.card : ℝ) ≤ ((restCube i₀ i₁).card : ℝ) * 10 := by
      exact_mod_cast (by rw [mul_comm]; exact Finset.card_le_mul_card_image S 10 hfiber :
        S.card ≤ (S.image (restProj i₀ i₁)).card * 10).trans
        (Nat.mul_le_mul_right 10 (Finset.card_le_card himg_sub))
    calc (nlsSumCount d N a m : ℝ) ≤ ((restCube i₀ i₁).card : ℝ) * 10 := hcard_S_real
      _ ≤ (7 * N) ^ (d - 2) * 10 := mul_le_mul_of_nonneg_right (hrest_card hi_ne) (by norm_num)
      _ ≤ C_large * (N ^ (d - 2) * N ^ ε) := by
            rw [mul_pow, show (7 : ℝ) ^ (d - 2) * N ^ (d - 2) * 10 = C_large * N ^ (d - 2) by
              dsimp [C_large]; ring]
            gcongr; exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN hε.le)
      _ ≤ max C_small C_large * N ^ ((d : ℝ) - 2 + ε) := by
            rw [hrpow_combine]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Papers.arxiv_2308_08411

end

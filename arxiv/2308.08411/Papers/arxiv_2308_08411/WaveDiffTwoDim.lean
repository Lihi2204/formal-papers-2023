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

/-!
# Two-Dimensional Wave Difference Lattice-Point Counting Estimate

Formalization of Lemma 3.1(3) (`\label{counting:wave}`, `\eqref{counting:eq3}` in dimension
$d = 2$) of Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`: for dyadic scales $A, N \ge 1$ and $a \in \mathbb{Z}^2$ with
$A / 2 \le |a| \le 2 A$, the sharp universal wave difference counting estimate is
$$\sup_{m \in \mathbb{Z}}
  \#\{n \in \mathbb{Z}^2 : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}
  \lesssim (\min(A, N))^{-1/2} N^2.$$
In particular, the $O(N^{3/2})$ bound holds whenever $|a| \ge N / 2$ (including $|a| \sim N$),
while the literal $O(N^{3/2})$ claim for unrestricted $A \ge 1$ fails at $A = 1$, $a = (1, 0)$,
$m = 0$, where the count is $\Omega(N^2)$.

## Main declarations

* `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim_general`: sharp universal
  $O((\min(A, N))^{-1/2} N^2)$ estimate for all $A, N \ge 1$ and $A / 2 \le |a| \le 2 A$.
* `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim_of_le`: $O(N^{3/2})$ bound for all
  $N \ge 1$ and $|a| \ge N / 2$.
* `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim`: $O(N^{3/2})$ bound for all $N \ge 1$
  and $N / 2 \le |a| \le 2 N$.
* `Papers.«arxiv-2308.08411».waveDiffCount_two_dim_unit_shift_ge`: lower bound
  $(1 / 4) N^2 \le \mathrm{waveDiffCount}(2, N, (1, 0), 0)$ for $N \ge 4$.
* `Papers.«arxiv-2308.08411».not_wave_counting_diff_two_dim_all_A`: disproof of the unrestricted
  $O(N^{3/2})$ bound over all $A, N \ge 1$.
-/

public section

namespace Papers.arxiv_2308_08411

private lemma rpow_three_halves {N : ℝ} (hN : 0 < N) : N ^ ((3 : ℝ) / 2) = N * Real.sqrt N := by
  rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hN, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_neg_half {M : ℝ} (hM : 0 ≤ M) : M ^ (-(1 : ℝ) / 2) = (Real.sqrt M)⁻¹ := by
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hM, Real.sqrt_eq_rpow]

private lemma card_waveDiff_cyl2_le {A N D R : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) (hR : 1 ≤ R)
    {a : Fin 2 → ℤ} (ha1 : A / 2 ≤ ‖toEuclid a‖) (T : Finset (Fin 2 → ℤ))
    (hRsq : 20 * (N ^ 2 / min A N) * D ≤ R ^ 2)
    (hT : ∀ n ∈ T, n ∈ dyadicShell 2 N ∧
      0 ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ D) :
    (T.card : ℝ) ≤ 128 * N * R := by
  classical
  let M : ℝ := min A N
  have hM1 : 1 ≤ M := le_min hA hN
  have hMA : M ≤ A := min_le_left A N
  have hMN : M ≤ N := min_le_right A N
  let L : ℝ := 2 * N
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hsub : T ⊆ (latticeCube 2 (Nat.ceil L)).filter fun n ↦
      ‖toEuclid n‖ ≤ L ∧ ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ≤ R := by
    intro n hn
    obtain ⟨hn_shell, hΔ_lo, hΔ_hi⟩ := hT n hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_dyadicShell_iff.mp hn_shell
    obtain ⟨t, ht⟩ := waveDiff_perp_le (a := a) (n := n) (by linarith) (by linarith)
    have hb1 : 2 * ‖toEuclid n‖ ≤ 4 * N := by linarith
    have hb2 : 1 + ‖toEuclid n‖ / ‖toEuclid a‖ ≤ 5 * (N / M) := by
      have hdiv : ‖toEuclid n‖ / ‖toEuclid a‖ ≤ 4 * (N / M) := by
        calc ‖toEuclid n‖ / ‖toEuclid a‖
            ≤ (2 * N) / (M / 2) := div_le_div₀ (by positivity) hn_hi (by positivity) (by linarith)
          _ = 4 * (N / M) := by ring
      have h1le : 1 ≤ N / M := (one_le_div (by positivity)).mpr hMN
      linarith
    have h1 : 2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖) *
        (‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) ≤
        (4 * N) * (5 * (N / M)) * D := by gcongr
    have hprod : (4 * N) * (5 * (N / M)) * D = 20 * (N ^ 2 / M) * D := by ring
    have hsq : ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤ R ^ 2 := by linarith
    have hdist : ‖toEuclid n - t • toEuclid a‖ ≤ R := by
      have h2 := Real.le_sqrt_of_sq_le hsq; rwa [Real.sqrt_sq (by linarith)] at h2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn_shell).1, hn_hi, t, hdist⟩
  have hcyl := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (card_lattice_cylinder_le (k := 2) (by norm_num) (toEuclid a) hL hR)
  have hmin : min L R ≤ R := min_le_right L R
  calc (T.card : ℝ) ≤ (4 + 2 * (2 : ℝ)) ^ 2 * L * (min L R) ^ (2 - 1) := hcyl
    _ ≤ (4 + 2 * (2 : ℝ)) ^ 2 * L * R ^ 1 := by rw [show 2 - 1 = 1 by norm_num]; gcongr
    _ = 128 * N * R := by dsimp [L]; ring

private lemma card_waveDiff_zero_branch {A N : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) (a : Fin 2 → ℤ)
    (S : Finset (Fin 2 → ℤ)) [DecidablePred fun n ↦ ‖toEuclid (a + n)‖ < 1] :
    ((S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1).card : ℝ) ≤
      (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 := by
  let M : ℝ := min A N
  have hM1 : 1 ≤ M := le_min hA hN
  have hMN : M ≤ N := min_le_right A N
  have hsub : (S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1) ⊆ {-a} := by
    intro n hn
    have hlt : ‖toEuclid (a + n)‖ < 1 := (Finset.mem_filter.mp hn).2
    have hsq : ‖toEuclid (a + n)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (toEuclid (a + n))]
    rw [norm_toEuclid_sq, Fin.sum_univ_two] at hsq
    simp only [Pi.add_apply, Int.cast_add] at hsq
    have hint : (a 0 + n 0) ^ 2 + (a 1 + n 1) ^ 2 < 1 := by exact_mod_cast hsq
    have h0 : a 0 + n 0 = 0 := by nlinarith
    have h1 : a 1 + n 1 = 0 := by nlinarith
    rw [Finset.mem_singleton]; ext k; fin_cases k <;> simp <;> omega
  have hcard : ((S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1).card : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  have hsqrt_le : Real.sqrt M ≤ N ^ 2 := by
    have hN2 : N ≤ N ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hone_le : 1 ≤ M ^ (-(1 : ℝ) / 2) * N ^ 2 := by
    rw [rpow_neg_half (by linarith), inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr (by linarith))]
    exact hsqrt_le
  exact hcard.trans hone_le

private lemma card_waveDiff_fiber_bucket_le {N : ℝ} (hN : 1 ≤ N) (a : Fin 2 → ℤ) (m : ℤ)
    {η : ℝ} (hη : 0 < η) (i : Fin 2) (pos : Bool) (B_ip : Finset (Fin 2 → ℤ))
    (hmem : ∀ n ∈ B_ip, n ∈ dyadicShell 2 N ∧ 1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      η ≤ (if pos then (1 : ℝ) else -1) *
        (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n).ofLp i) :
    (B_ip.card : ℝ) ≤ (7 * N) * (6 + 24 / η) := by
  classical
  let B : ℕ := Nat.ceil (2 * N)
  let proj : (Fin 2 → ℤ) → ℤ := fun n ↦ n (1 - i)
  let coord : (Fin 2 → ℤ) → ℤ := fun n ↦ n i
  let I_B : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have himg_sub : B_ip.image proj ⊆ I_B := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hmem n hn).1).1 (1 - i)
  have hIB_card : (I_B.card : ℝ) ≤ 7 * N := by
    have hnat : I_B.card = 2 * B + 1 := by dsimp [I_B]; rw [Int.card_Icc]; omega
    have hceil : (B : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hcast : (I_B.card : ℝ) = ((2 * B + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast]; push_cast; linarith
  have hfiber : ∀ y ∈ B_ip.image proj,
      ((B_ip.filter fun n ↦ proj n = y).card : ℝ) ≤ 6 + 24 / η := by
    intro y _
    let F_y := B_ip.filter fun n ↦ proj n = y
    have hinj : Set.InjOn coord (↑F_y : Set (Fin 2 → ℤ)) := by
      intro n₁ hn₁ n₂ hn₂ hcoord
      have hy₁ : n₁ (1 - i) = y := (Finset.mem_filter.mp hn₁).2
      have hy₂ : n₂ (1 - i) = y := (Finset.mem_filter.mp hn₂).2
      ext k; fin_cases i <;> fin_cases k <;> simp_all [coord]
    let c : ℝ := (a i : ℝ); let ρ₀ : ℝ := (y : ℝ); let ρ₁ : ℝ := (a (1 - i) + y : ℝ)
    let S_fib := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
      1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧ 1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - (m : ℝ)| ≤ 2 ∧
      η ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
          (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))
    have hsub_fib : F_y.image coord ⊆ S_fib := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnB, hny⟩
      obtain ⟨hn_shell, han1, hm_cond, hgrad_cond⟩ := hmem n hnB
      have hsq_n : ‖toEuclid n‖ = Real.sqrt ((coord n : ℝ) ^ 2 + ρ₀ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_toEuclid_sq, Fin.sum_univ_two]
        congr 1; fin_cases i
        · have h1 : n 1 = y := hny; simp [coord, ρ₀, h1, add_comm]
        · have h0 : n 0 = y := hny; simp [coord, ρ₀, h0, add_comm]
      have hsq_an : ‖toEuclid (a + n)‖ = Real.sqrt (((coord n : ℝ) + c) ^ 2 + ρ₁ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_toEuclid_sq, Fin.sum_univ_two]
        simp only [Pi.add_apply, Int.cast_add]; congr 1; fin_cases i
        · have h1 : n 1 = y := hny; simp [coord, c, ρ₁, h1]; ring
        · have h0 : n 0 = y := hny; simp [coord, c, ρ₁, h0]; ring
      have hgrad_eq :
          (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n).ofLp i =
          ((coord n : ℝ) + c) / Real.sqrt (((coord n : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
            (coord n : ℝ) / Real.sqrt ((coord n : ℝ) ^ 2 + ρ₀ ^ 2) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, toEuclid_apply, Pi.add_apply, Int.cast_add,
          smul_eq_mul, inv_mul_eq_div]
        rw [hsq_an, hsq_n]; ring
      rw [hsq_an, hsq_n] at hm_cond; rw [hgrad_eq] at hgrad_cond
      have hn_norm : N / 2 ≤ ‖toEuclid n‖ := (mem_dyadicShell_iff.mp hn_shell).1
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn_shell).1 i, ?_, ?_, hm_cond, hgrad_cond⟩
      · rw [← hsq_n]; linarith
      · rw [← hsq_an]; exact han1
    have hle1 : (F_y.card : ℝ) ≤ (S_fib.card : ℝ) := by
      rw [(Finset.card_image_of_injOn hinj).symm]; exact_mod_cast Finset.card_le_card hsub_fib
    exact hle1.trans (card_waveDiff_fiber_le B c ρ₀ ρ₁ (m : ℝ) η hη pos)
  have hsum : B_ip.card = ∑ y ∈ B_ip.image proj, (B_ip.filter fun n ↦ proj n = y).card :=
    Finset.card_eq_sum_card_fiberwise fun n hn ↦ Finset.mem_image_of_mem proj hn
  have hcard_img : ((B_ip.image proj).card : ℝ) ≤ (I_B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card himg_sub
  calc (B_ip.card : ℝ)
      = ∑ y ∈ B_ip.image proj, ((B_ip.filter fun n ↦ proj n = y).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _y ∈ B_ip.image proj, (6 + 24 / η) := Finset.sum_le_sum fun y hy ↦ hfiber y hy
    _ = ((B_ip.image proj).card : ℝ) * (6 + 24 / η) := by simp [mul_add]
    _ ≤ (I_B.card : ℝ) * (6 + 24 / η) := mul_le_mul_of_nonneg_right hcard_img (by positivity)
    _ ≤ (7 * N) * (6 + 24 / η) := mul_le_mul_of_nonneg_right hIB_card (by positivity)

private lemma card_waveDiff_band_small_le {A N : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) {a : Fin 2 → ℤ}
    (ha1 : A / 2 ≤ ‖toEuclid a‖) (T : Finset (Fin 2 → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell 2 N ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ 1) :
    (T.card : ℝ) ≤ 640 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 := by
  let M : ℝ := min A N
  have hM1 : 1 ≤ M := le_min hA hN
  have hMN : M ≤ N := min_le_right A N
  let R : ℝ := 5 * N / Real.sqrt M
  have hsqrt_le_N : Real.sqrt M ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hR : 1 ≤ R := by
    dsimp [R]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    linarith
  have hRsq : 20 * (N ^ 2 / M) * 1 ≤ R ^ 2 := by
    dsimp [R]
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hnonneg : 0 ≤ N ^ 2 / M := by positivity
    linarith [show (5 : ℝ) ^ 2 * N ^ 2 / M = 25 * (N ^ 2 / M) by ring]
  have hcyl := card_waveDiff_cyl2_le hA hN hR ha1 T hRsq fun n hn ↦ by
    obtain ⟨hn_shell, hΔ⟩ := hT n hn
    have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext k; simp [toEuclid_apply]
    have h1 : ‖toEuclid (a + n)‖ - ‖toEuclid n‖ ≤ ‖toEuclid a‖ := by
      have := norm_add_le (toEuclid a) (toEuclid n); rw [← hadd] at this; linarith
    have h2 : ‖toEuclid n‖ - ‖toEuclid (a + n)‖ ≤ ‖toEuclid a‖ := by
      have := norm_sub_le (toEuclid (a + n)) (toEuclid a)
      rw [hadd, add_sub_cancel_left, ← hadd] at this; linarith
    exact ⟨hn_shell, by linarith [abs_sub_le_iff.mpr ⟨h1, h2⟩], hΔ⟩
  calc (T.card : ℝ) ≤ 128 * N * R := hcyl
    _ = 640 * (Real.sqrt M)⁻¹ * N ^ 2 := by dsimp [R]; ring
    _ = 640 * M ^ (-(1 : ℝ) / 2) * N ^ 2 := by rw [rpow_neg_half (by linarith)]

private lemma card_waveDiff_band_large_le {A N : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) {a : Fin 2 → ℤ}
    (ha1 : A / 2 ≤ ‖toEuclid a‖) (ha2 : ‖toEuclid a‖ ≤ 2 * A) (m : ℤ) (L0 : ℝ)
    (T : Finset (Fin 2 → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell 2 N ∧ 1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      1 < ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      L0 ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ L0 + 4) :
    (T.card : ℝ) ≤ 4368 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 := by
  classical
  by_cases hemp : T = ∅
  · subst hemp; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  let M : ℝ := min A N
  have hM1 : 1 ≤ M := le_min hA hN
  have hMA : M ≤ A := min_le_left A N
  have hMN : M ≤ N := min_le_right A N
  let Delta1 : ℝ := max 1 L0
  have hD1_ge1 : 1 ≤ Delta1 := le_max_left 1 L0
  have hD1_le_4M : Delta1 ≤ 4 * M := by
    obtain ⟨hn0_shell, _, _, _, hL0, _⟩ := hT n0 hn0
    obtain ⟨_, hn0_hi⟩ := mem_dyadicShell_iff.mp hn0_shell
    have hD_le_2A : ‖toEuclid a‖ - |‖toEuclid (a + n0)‖ - ‖toEuclid n0‖| ≤ 2 * A := by
      linarith [abs_nonneg (‖toEuclid (a + n0)‖ - ‖toEuclid n0‖)]
    have hD_le_4N : ‖toEuclid a‖ - |‖toEuclid (a + n0)‖ - ‖toEuclid n0‖| ≤ 4 * N := by
      have hadd : toEuclid (a + n0) = toEuclid a + toEuclid n0 := by ext k; simp [toEuclid_apply]
      have htri : ‖toEuclid a‖ ≤ ‖toEuclid (a + n0)‖ + ‖toEuclid n0‖ := by
        have := norm_sub_le (toEuclid (a + n0)) (toEuclid n0)
        rw [hadd, add_sub_cancel_right, ← hadd] at this
        exact this
      have habs : ‖toEuclid (a + n0)‖ - ‖toEuclid n0‖ ≤ |‖toEuclid (a + n0)‖ - ‖toEuclid n0‖| :=
        le_abs_self _
      linarith
    have hL0_le : L0 ≤ 4 * M := by
      dsimp [M]; rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact le_min (by linarith) (by linarith)
    exact max_le (by linarith) hL0_le
  have hD_lo_all : ∀ n ∈ T, Delta1 ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| := by
    intro n hn; obtain ⟨_, _, _, h1, hL0, _⟩ := hT n hn
    exact max_le (by linarith) hL0
  let η : ℝ := Real.sqrt (Delta1 * M / (32 * N ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  let bucket : Fin 2 × Bool → Finset (Fin 2 → ℤ) := fun p ↦ T.filter fun n ↦
    η ≤ (if p.2 then (1 : ℝ) else -1) *
      (‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n).ofLp p.1
  have hsub_buck : T ⊆ Finset.univ.biUnion bucket := by
    intro n hn; obtain ⟨hn_shell, han1, _, _, _, _⟩ := hT n hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_dyadicShell_iff.mp hn_shell
    have hD_lo := hD_lo_all n hn
    have hn_pos : 0 < ‖toEuclid n‖ := by linarith
    have han_pos : 0 < ‖toEuclid (a + n)‖ := by linarith
    let grad := ‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n
    have hgrad_sq : Delta1 * M / (16 * N ^ 2) ≤ ‖grad‖ ^ 2 := by
      rw [waveDiff_grad_eq hn_pos han_pos]
      have han_hi : ‖toEuclid (a + n)‖ ≤ 2 * (A + N) := by
        have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext k; simp [toEuclid_apply]
        calc ‖toEuclid (a + n)‖ = ‖toEuclid a + toEuclid n‖ := by rw [hadd]
          _ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := norm_add_le _ _
          _ ≤ 2 * (A + N) := by linarith
      have hnum : Delta1 * (A / 2) ≤
          ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 := by
        have hfac : ‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2 =
            (‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) *
              (‖toEuclid a‖ + |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) := by
          rw [← sq_abs (‖toEuclid (a + n)‖ - ‖toEuclid n‖)]; ring
        rw [hfac]
        have hsum : A / 2 ≤ ‖toEuclid a‖ + |‖toEuclid (a + n)‖ - ‖toEuclid n‖| := by
          linarith [abs_nonneg (‖toEuclid (a + n)‖ - ‖toEuclid n‖)]
        nlinarith
      have hden : ‖toEuclid n‖ * ‖toEuclid (a + n)‖ ≤ 4 * N * (A + N) := by nlinarith
      have hM_sum : M * (A + N) ≤ 2 * A * N := by
        dsimp [M]
        rcases le_total A N with hAN | hNA
        · rw [min_eq_left hAN]; nlinarith
        · rw [min_eq_right hNA]; nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Delta1 * M * (‖toEuclid n‖ * ‖toEuclid (a + n)‖)
          ≤ Delta1 * M * (4 * N * (A + N)) := by gcongr
        _ = 4 * Delta1 * N * (M * (A + N)) := by ring
        _ ≤ 4 * Delta1 * N * (2 * A * N) := by gcongr
        _ = Delta1 * (A / 2) * (16 * N ^ 2) := by ring
        _ ≤ (‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2) * (16 * N ^ 2) := by
            gcongr
    have hgrad_norm : Real.sqrt (Delta1 * M / (16 * N ^ 2)) ≤ ‖grad‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hgrad_sq⟩
    obtain ⟨i, pos, hcoord⟩ := exists_coord_ge_norm_div_sqrt (d := 2) (by norm_num) grad
    have hη_eq : η * Real.sqrt 2 = Real.sqrt (Delta1 * M / (16 * N ^ 2)) := by
      dsimp [η]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hη_le : η ≤ ‖grad‖ / Real.sqrt 2 :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (hη_eq.trans_le hgrad_norm)
    exact Finset.mem_biUnion.mpr ⟨(i, pos), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hn, hη_le.trans hcoord⟩⟩
  have hsum_le : (T.card : ℝ) ≤ 28 * N * (6 + 24 / η) := by
    have h1 : T.card ≤ ∑ p : Fin 2 × Bool, (bucket p).card :=
      (Finset.card_le_card hsub_buck).trans Finset.card_biUnion_le
    have h2 : (T.card : ℝ) ≤ ∑ p : Fin 2 × Bool, ((bucket p).card : ℝ) := by exact_mod_cast h1
    calc (T.card : ℝ) ≤ ∑ p : Fin 2 × Bool, ((bucket p).card : ℝ) := h2
      _ ≤ ∑ _p : Fin 2 × Bool, (7 * N) * (6 + 24 / η) := Finset.sum_le_sum fun p _ ↦
          card_waveDiff_fiber_bucket_le hN a m hη p.1 p.2 (bucket p) fun n hn ↦ by
            rcases Finset.mem_filter.mp hn with ⟨hnT, hslope⟩
            obtain ⟨hn_shell, han1, hm_cond, _, _, _⟩ := hT n hnT
            exact ⟨hn_shell, han1, hm_cond, hslope⟩
      _ = 28 * N * (6 + 24 / η) := by simp; ring
  have hprod_one : η * Real.sqrt (32 * N ^ 2 / (Delta1 * M)) = 1 := by
    dsimp [η]; rw [← Real.sqrt_mul (by positivity),
      show Delta1 * M / (32 * N ^ 2) * (32 * N ^ 2 / (Delta1 * M)) = 1 by field_simp,
      Real.sqrt_one]
  have hinv_η : 1 / η = Real.sqrt (32 * N ^ 2 / (Delta1 * M)) :=
    (div_eq_iff hη.ne').mpr (by linarith)
  have hsqrt_Ndiv :
      Real.sqrt (N ^ 2 / (Delta1 * M)) = N / Real.sqrt (Delta1 * M) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  have hsqrt_32 :
      Real.sqrt (32 * N ^ 2 / (Delta1 * M)) ≤ 6 * (N / Real.sqrt (Delta1 * M)) := by
    rw [show 32 * N ^ 2 / (Delta1 * M) = 32 * (N ^ 2 / (Delta1 * M)) by ring,
      Real.sqrt_mul (by norm_num), hsqrt_Ndiv]
    have h32 : Real.sqrt 32 ≤ 6 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    gcongr
  have h1_le_sqrt : 1 ≤ 2 * (N / Real.sqrt (Delta1 * M)) := by
    have hDM_le : Delta1 * M ≤ 4 * N ^ 2 := by nlinarith
    have hsq_le : Real.sqrt (Delta1 * M) ≤ 2 * N :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hsqrt_mono : N / Real.sqrt (Delta1 * M) ≤ N / Real.sqrt M := by
    gcongr
    nlinarith
  have hterm : 6 + 24 / η ≤ 156 * (N / Real.sqrt M) := by
    rw [show 24 / η = 24 * (1 / η) by ring, hinv_η]
    linarith
  calc (T.card : ℝ) ≤ 28 * N * (6 + 24 / η) := hsum_le
    _ ≤ 28 * N * (156 * (N / Real.sqrt M)) := by gcongr
    _ = 4368 * (Real.sqrt M)⁻¹ * N ^ 2 := by ring
    _ = 4368 * M ^ (-(1 : ℝ) / 2) * N ^ 2 := by rw [rpow_neg_half (by linarith)]

private lemma card_waveDiff_half_le {A N : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) {a : Fin 2 → ℤ}
    (ha1 : A / 2 ≤ ‖toEuclid a‖) (ha2 : ‖toEuclid a‖ ≤ 2 * A) (m : ℤ) (L0 : ℝ)
    (T : Finset (Fin 2 → ℤ))
    (hT : ∀ n ∈ T, n ∈ dyadicShell 2 N ∧ 1 ≤ ‖toEuclid (a + n)‖ ∧
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2 ∧
      L0 ≤ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ∧
      ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ L0 + 4) :
    (T.card : ℝ) ≤ 5008 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 := by
  classical
  let T1 := T.filter fun n ↦ ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖| ≤ 1
  let T2 := T.filter fun n ↦ 1 < ‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|
  have hsub : T ⊆ T1 ∪ T2 := fun n hn ↦ by
    simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt (‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) 1 with h | h
    · exact Or.inl ⟨hn, h⟩
    · exact Or.inr ⟨hn, h⟩
  have h1 : (T1.card : ℝ) ≤ 640 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 :=
    card_waveDiff_band_small_le hA hN ha1 T1 fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnT, hle⟩; exact ⟨(hT n hnT).1, hle⟩
  have h2 : (T2.card : ℝ) ≤ 4368 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 :=
    card_waveDiff_band_large_le hA hN ha1 ha2 m L0 T2 fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnT, hgt⟩
      obtain ⟨hA', hB, hC, hD, hE⟩ := hT n hnT; exact ⟨hA', hB, hC, hgt, hD, hE⟩
  have hcard : (T.card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le T1 T2)
  linarith

/-- Sharp universal two-dimensional wave difference counting bound: there exists an absolute
constant $C > 0$ such that for all dyadic scales $A, N \ge 1$, every $a \in \mathbb{Z}^2$ with
$A / 2 \le |a| \le 2 A$, and every $m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^2 : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}
  \le C (\min(A, N))^{-1/2} N^2.$$ -/
theorem wave_counting_diff_two_dim_general :
    ∃ C : ℝ, 0 < C ∧ ∀ A N : ℝ, 1 ≤ A → 1 ≤ N →
      ∀ a : Fin 2 → ℤ, A / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * A →
        ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 := by
  classical
  refine ⟨10017, by norm_num, fun A N hA hN a ha1 ha2 m ↦ ?_⟩
  let S := (dyadicShell 2 N).filter fun n ↦ |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2
  have hred : (waveDiffCount 2 N a m : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast waveDiffCount_le_normDiff 2 N a m
  let S0 := S.filter fun n ↦ ‖toEuclid (a + n)‖ < 1
  let Spos := S.filter fun n ↦ 1 ≤ ‖toEuclid (a + n)‖ ∧ ‖toEuclid n‖ ≤ ‖toEuclid (a + n)‖
  let Sneg := S.filter fun n ↦ 1 ≤ ‖toEuclid (a + n)‖ ∧ ‖toEuclid (a + n)‖ < ‖toEuclid n‖
  have hsub : S ⊆ S0 ∪ (Spos ∪ Sneg) := by
    intro n hn; simp only [S0, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge ‖toEuclid (a + n)‖ 1 with h0 | h1
    · exact Or.inl ⟨hn, h0⟩
    · rcases le_or_gt ‖toEuclid n‖ ‖toEuclid (a + n)‖ with hp | hm
      · exact Or.inr (Or.inl ⟨hn, h1, hp⟩)
      · exact Or.inr (Or.inr ⟨hn, h1, hm⟩)
  have hS0 : (S0.card : ℝ) ≤ (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 :=
    card_waveDiff_zero_branch hA hN a S
  have hSpos : (Spos.card : ℝ) ≤ 5008 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 :=
    card_waveDiff_half_le hA hN ha1 ha2 m (‖toEuclid a‖ - (m : ℝ) - 2) Spos fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnS, han1, hle⟩
      rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm_cond⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; rw [abs_le] at hm_cond
      exact ⟨hn_shell, han1, abs_le.mpr hm_cond, by linarith, by linarith⟩
  have hSneg : (Sneg.card : ℝ) ≤ 5008 * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2 :=
    card_waveDiff_half_le hA hN ha1 ha2 m (‖toEuclid a‖ + (m : ℝ) - 2) Sneg fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnS, han1, hgt⟩
      rcases Finset.mem_filter.mp hnS with ⟨hn_shell, hm_cond⟩
      rw [abs_of_neg (sub_neg.mpr hgt)]; rw [abs_le] at hm_cond
      exact ⟨hn_shell, han1, abs_le.mpr hm_cond, by linarith, by linarith⟩
  have hcard : (S.card : ℝ) ≤ (S0.card : ℝ) + ((Spos.card : ℝ) + (Sneg.card : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le S0 (Spos ∪ Sneg)).trans
        (Nat.add_le_add_left (Finset.card_union_le Spos Sneg) _))
  linarith

/-- Two-dimensional wave difference counting bound for shifts of norm $|a| \ge N / 2$: there
exists an absolute constant $C > 0$ such that for every $N \ge 1$, every $a \in \mathbb{Z}^2$ with
$N / 2 \le |a|$, and every $m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^2 : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}
  \le C N^{3/2}.$$ -/
theorem wave_counting_diff_two_dim_of_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin 2 → ℤ,
      N / 2 ≤ ‖toEuclid a‖ →
        ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * N ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hgen⟩ := wave_counting_diff_two_dim_general
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun N hN a ha1 m ↦ ?_⟩
  have ha_ge1 : 1 ≤ ‖toEuclid a‖ := by
    have hpos : 0 < ‖toEuclid a‖ ^ 2 := by nlinarith
    rw [norm_toEuclid_sq, Fin.sum_univ_two] at hpos
    have hint : (0 : ℤ) < a 0 ^ 2 + a 1 ^ 2 := by exact_mod_cast hpos
    have hint1 : (1 : ℤ) ≤ a 0 ^ 2 + a 1 ^ 2 := by omega
    have hsq1 : (1 : ℝ) ≤ ‖toEuclid a‖ ^ 2 := by
      rw [norm_toEuclid_sq, Fin.sum_univ_two]; exact_mod_cast hint1
    nlinarith [norm_nonneg (toEuclid a)]
  have hbound := hgen ‖toEuclid a‖ N ha_ge1 hN a (by linarith) (by linarith) m
  have hmin_ge : N / 2 ≤ min ‖toEuclid a‖ N := le_min ha1 (by linarith)
  have hsqrt_le : Real.sqrt (N / 2) ≤ Real.sqrt (min ‖toEuclid a‖ N) := Real.sqrt_le_sqrt hmin_ge
  have hinv_le : (Real.sqrt (min ‖toEuclid a‖ N))⁻¹ ≤ Real.sqrt 2 * (Real.sqrt N)⁻¹ := by
    have hsq_div : Real.sqrt (N / 2) = Real.sqrt N / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hpos : 0 < Real.sqrt (N / 2) := Real.sqrt_pos.mpr (by linarith)
    calc (Real.sqrt (min ‖toEuclid a‖ N))⁻¹
        ≤ (Real.sqrt (N / 2))⁻¹ := inv_anti₀ hpos hsqrt_le
      _ = (Real.sqrt N / Real.sqrt 2)⁻¹ := by rw [hsq_div]
      _ = Real.sqrt 2 * (Real.sqrt N)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hrpow_id : (Real.sqrt N)⁻¹ * N ^ 2 = N ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves (by linarith)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
    have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp
    nlinarith
  calc (waveDiffCount 2 N a m : ℝ)
      ≤ C₀ * (min ‖toEuclid a‖ N) ^ (-(1 : ℝ) / 2) * N ^ 2 := hbound
    _ = C₀ * (Real.sqrt (min ‖toEuclid a‖ N))⁻¹ * N ^ 2 := by
        rw [rpow_neg_half (by linarith)]
    _ ≤ C₀ * (Real.sqrt 2 * (Real.sqrt N)⁻¹) * N ^ 2 := by gcongr
    _ = (C₀ * Real.sqrt 2) * ((Real.sqrt N)⁻¹ * N ^ 2) := by ring
    _ = (C₀ * Real.sqrt 2) * N ^ ((3 : ℝ) / 2) := by rw [hrpow_id]

/-- Two-dimensional wave difference counting bound for shifts $a \in \mathbb{Z}^2$ at scale
$|a| \sim N$: there exists an absolute constant $C > 0$ such that for every $N \ge 1$, every
$a \in \mathbb{Z}^2$ with $N / 2 \le |a| \le 2 N$, and every $m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^2 : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}
  \le C N^{3/2}.$$ -/
theorem wave_counting_diff_two_dim :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin 2 → ℤ,
      N / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * N →
        ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * N ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := wave_counting_diff_two_dim_of_le
  exact ⟨C, hC, fun N hN a ha1 _ m ↦ h N hN a ha1 m⟩

private lemma abs_japaneseBracket_sub_le {d : ℕ} (a n : Fin d → ℤ) :
    |japaneseBracket (a + n) - japaneseBracket n| ≤ ‖toEuclid a‖ := by
  rw [japaneseBracket_def, japaneseBracket_def]
  set x : ℝ := ‖toEuclid (a + n)‖
  set y : ℝ := ‖toEuclid n‖
  set u : ℝ := Real.sqrt (1 + x ^ 2)
  set v : ℝ := Real.sqrt (1 + y ^ 2)
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hu : x ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hv : y ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hv1 : 1 ≤ v := Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])
  have hprod : (u - v) * (u + v) = (x - y) * (x + y) := by
    have hu2 : u ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs_uv : |u - v| ≤ |x - y| := by
    have hmul : |u - v| * (u + v) ≤ |x - y| * (u + v) := by
      calc |u - v| * (u + v)
          = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_pos (show 0 < u + v by linarith)]
        _ = |(x - y) * (x + y)| := by rw [hprod]
        _ = |x - y| * (x + y) := by rw [abs_mul, abs_of_nonneg (show 0 ≤ x + y by linarith)]
        _ ≤ |x - y| * (u + v) := by gcongr
    exact le_of_mul_le_mul_right hmul (by linarith)
  have hsub_eq : toEuclid (a + n) - toEuclid n = toEuclid a := by
    ext k; simp [toEuclid_apply]
  have hxy : |x - y| ≤ ‖toEuclid a‖ := by
    calc |x - y| ≤ ‖toEuclid (a + n) - toEuclid n‖ := abs_norm_sub_norm_le _ _
      _ = ‖toEuclid a‖ := by rw [hsub_eq]
  exact habs_uv.trans hxy

private lemma norm_toEuclid_unit_e0 : ‖toEuclid (![1, 0] : Fin 2 → ℤ)‖ = 1 := by
  have hsq : ‖toEuclid (![1, 0] : Fin 2 → ℤ)‖ ^ 2 = 1 := by
    rw [norm_toEuclid_sq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (toEuclid (![1, 0] : Fin 2 → ℤ))]

/-- Explicit quadratic lower bound for the unit shift $a = (1, 0)$ and $m = 0$: for every
$N \ge 4$, the wave difference count satisfies $(1 / 4) N^2 \le \mathrm{waveDiffCount}(2, N,
(1, 0), 0)$, demonstrating that the scale-dependent factor $(\min(A, N))^{-1/2}$ is sharp when
$A \ll N$. -/
theorem waveDiffCount_two_dim_unit_shift_ge {N : ℝ} (hN : 4 ≤ N) :
    (1 / 4 : ℝ) * N ^ 2 ≤ (waveDiffCount 2 N ![1, 0] 0 : ℝ) := by
  classical
  have hcount_eq : waveDiffCount 2 N ![1, 0] 0 = (dyadicShell 2 N).card := by
    refine congrArg Finset.card (Finset.filter_true_of_mem fun n _ ↦ ?_)
    simp only [Int.cast_zero, sub_zero]
    exact (abs_japaneseBracket_sub_le (![1, 0] : Fin 2 → ℤ) n).trans_eq norm_toEuclid_unit_e0
  rw [hcount_eq]
  let a0 : ℤ := ⌈N / 2⌉
  let b0 : ℤ := ⌊N⌋
  let I1 : Finset ℤ := Finset.Icc a0 b0
  let I2 : Finset ℤ := Finset.Icc (0 : ℤ) b0
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun p ↦ ![p.1, p.2]
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have h0 : p.1 = q.1 := by simpa [f] using congrFun hpq 0
    have h1 : p.2 = q.2 := by simpa [f] using congrFun hpq 1
    exact Prod.ext h0 h1
  have hsub : (I1 ×ˢ I2).image f ⊆ dyadicShell 2 N := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨ha0, hb1⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨h02, hb2⟩
    have hx_lo : N / 2 ≤ (p.1 : ℝ) := (Int.le_ceil (N / 2)).trans (by exact_mod_cast ha0)
    have hx_hi : (p.1 : ℝ) ≤ N := (by exact_mod_cast hb1 : (p.1 : ℝ) ≤ (b0 : ℝ)).trans
      (Int.floor_le N)
    have hy_lo : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h02
    have hy_hi : (p.2 : ℝ) ≤ N := (by exact_mod_cast hb2 : (p.2 : ℝ) ≤ (b0 : ℝ)).trans
      (Int.floor_le N)
    have hsq : ‖toEuclid (f p)‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      rw [norm_toEuclid_sq, Fin.sum_univ_two]; simp [f]
    rw [mem_dyadicShell_iff]
    constructor
    · nlinarith [norm_nonneg (toEuclid (f p))]
    · nlinarith [norm_nonneg (toEuclid (f p))]
  have hcard_le : ((I1 ×ˢ I2).card : ℝ) ≤ ((dyadicShell 2 N).card : ℝ) := by
    rw [← Finset.card_image_of_injective (I1 ×ˢ I2) hf_inj]
    exact_mod_cast Finset.card_le_card hsub
  have ha0_lt : (a0 : ℝ) < N / 2 + 1 := Int.ceil_lt_add_one (N / 2)
  have hb0_gt : N - 1 < (b0 : ℝ) := Int.sub_one_lt_floor N
  have hab : a0 ≤ b0 := by
    have : (a0 : ℝ) < (b0 : ℝ) := by linarith
    exact_mod_cast this.le
  have hb0_nn : (0 : ℤ) ≤ b0 := by
    have : (0 : ℝ) ≤ (b0 : ℝ) := by linarith
    exact_mod_cast this
  have hI1_card : (N / 4 : ℝ) ≤ (I1.card : ℝ) := by
    have hnat : I1.card = (b0 + 1 - a0).toNat := by dsimp [I1]; exact Int.card_Icc a0 b0
    have hcast : (I1.card : ℝ) = (b0 : ℝ) + 1 - (a0 : ℝ) := by
      rw [hnat]
      have hnn : (0 : ℤ) ≤ b0 + 1 - a0 := by omega
      have hz : ((b0 + 1 - a0).toNat : ℤ) = b0 + 1 - a0 := Int.toNat_of_nonneg hnn
      exact_mod_cast hz
    linarith
  have hI2_card : N ≤ (I2.card : ℝ) := by
    have hnat : I2.card = (b0 + 1 - 0).toNat := by dsimp [I2]; exact Int.card_Icc 0 b0
    have hcast : (I2.card : ℝ) = (b0 : ℝ) + 1 := by
      rw [hnat]
      have hnn : (0 : ℤ) ≤ b0 + 1 - 0 := by omega
      have hz : ((b0 + 1 - 0).toNat : ℤ) = b0 + 1 := by omega
      exact_mod_cast hz
    linarith
  calc (1 / 4 : ℝ) * N ^ 2 = (N / 4) * N := by ring
    _ ≤ (I1.card : ℝ) * (I2.card : ℝ) := by gcongr
    _ = ((I1 ×ˢ I2).card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ ((dyadicShell 2 N).card : ℝ) := hcard_le

/-- Disproof of the literal unrestricted $O(N^{3/2})$ wave difference bound over all dyadic
scales $A, N \ge 1$ and $|a| \sim A$: taking $A = 1$, $a = (1, 0)$, $m = 0$, and $N$ large yields
a quadratic lower bound $\Omega(N^2)$ exceeding $C N^{3/2}$. -/
theorem not_wave_counting_diff_two_dim_all_A :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ A N : ℝ, 1 ≤ A → 1 ≤ N →
      ∀ a : Fin 2 → ℤ, A / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * A →
        ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * N ^ ((3 : ℝ) / 2) := by
  rintro ⟨C, hC, hbound⟩
  let N : ℝ := max 4 ((4 * C + 1) ^ 2)
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by linarith
  have hN_big : (4 * C + 1) ^ 2 ≤ N := le_max_right _ _
  have hupper : (waveDiffCount 2 N ![1, 0] 0 : ℝ) ≤ C * N ^ ((3 : ℝ) / 2) := by
    refine hbound 1 N le_rfl hN1 ![1, 0] ?_ ?_ 0
    · rw [norm_toEuclid_unit_e0]; norm_num
    · rw [norm_toEuclid_unit_e0]; norm_num
  have hlower : (1 / 4 : ℝ) * N ^ 2 ≤ (waveDiffCount 2 N ![1, 0] 0 : ℝ) :=
    waveDiffCount_two_dim_unit_shift_ge hN4
  have hcmp : (1 / 4 : ℝ) * N ^ 2 ≤ C * (N * Real.sqrt N) := by
    rw [← rpow_three_halves (by linarith)]
    exact hlower.trans hupper
  have hsqrt_ge : 4 * C + 1 ≤ Real.sqrt N := by
    have h1 := Real.sqrt_le_sqrt hN_big
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hstrict : C * (N * Real.sqrt N) < (1 / 4 : ℝ) * N ^ 2 := by
    have hpos : 0 < N * Real.sqrt N := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have h1 : (4 * C + 1) * (N * Real.sqrt N) ≤ Real.sqrt N * (N * Real.sqrt N) := by gcongr
    have h2 : Real.sqrt N * (N * Real.sqrt N) = N ^ 2 := by nlinarith
    linarith
  linarith

end Papers.arxiv_2308_08411

end

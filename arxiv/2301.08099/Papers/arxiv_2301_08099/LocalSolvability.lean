module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debopam Chakraborty, Vinodkumar Ghale,
   "Heronian elliptic curves and the size of the $2$-Selmer group", arXiv:2301.08099,
   https://arxiv.org/abs/2301.08099v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08099.PadicTools

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic

/-!
# Everywhere Local Solvability of Heronian Homogeneous Spaces

This module formalizes Section 3 (Lemmas 3.1, 3.2, 3.3, and 3.4) of Chakraborty and Ghale
(`arXiv:2301.08099v1`), proving that the candidate squarefree pairs $(b_1, b_2)$ identified in
Section 2 satisfy the local $2$-descent conditions at every finite place $\mathbb{Q}_l$ and at
$\mathbb{R}$, hence belong to `heronianSelmerGroup n hn`:

1. **Global-to-local assembly** (`mem_selmerGroup₂_of_padic_sols`): for any positive integers
   $b_1, b_2 \ge 1$ whose prime factors divide $2 n (n^2 + 1)$, solvability over $\mathbb{R}$ is
   automatic and solvability over $\mathbb{Q}_l$ for $l \mid 2 n (n^2 + 1)$ implies membership
   in `heronianSelmerGroup n hn`.
2. **Lemma 3.1 and Lemma 3.2**: for squarefree odd $n$ with
   $n^2 + 1 = 2q$ ($q$ prime), $(p, 1) \in S^{(2)}(E_n/\mathbb{Q})$ for every prime factor
   $p \mid n$ with $p \equiv 1 \pmod 8$, and $(p_1 p_2, 1) \in S^{(2)}(E_n/\mathbb{Q})$ for any
   prime factors $p_1, p_2 \mid n$ with $p_1 \equiv p_2 \equiv 5 \pmod 8$.
3. **Lemma 3.3**: for squarefree even $n$ with $n^2 + 1 = q$ ($q$ prime),
   $(p, 1) \in S^{(2)}(E_n/\mathbb{Q})$ for every prime factor $p \mid n$ with
   $p \equiv 1, 5 \pmod 8$.
4. **Lemma 3.4**: for squarefree odd $n$ with $n^2 + 1 = 2q$ ($q$ prime), if
   $n$ has no prime factor $p \equiv 5 \pmod 8$, then $(1, q) \in S^{(2)}(E_n/\mathbb{Q})$.

## Main declarations

- `Papers.arxiv_2301_08099.mem_selmerGroup₂_of_padic_sols`: assembly of local solutions at
  primes dividing $2 n (n^2 + 1)$ into `heronianSelmerGroup`.
- `Papers.arxiv_2301_08099.prime_one_mod_eight_mem_selmerGroup₂`: Lemma 3.1.
- `Papers.arxiv_2301_08099.prime_mul_five_mod_eight_mem_selmerGroup₂`: Lemma 3.2.
- `Papers.arxiv_2301_08099.even_prime_mem_selmerGroup₂`: Lemma 3.3.
- `Papers.arxiv_2301_08099.one_q_mem_selmerGroup₂`: Lemma 3.4.

## Source correspondence

- `main.tex` (`arXiv:2301.08099v1`):
  - Section 3, Lemma 3.1 (, lines 199–207): `prime_one_mod_eight_mem_selmerGroup₂`.
  - Section 3, Lemma 3.2 (, lines 208–211):
    `prime_mul_five_mod_eight_mem_selmerGroup₂`.
  - Section 3, Lemma 3.3 (, lines 212–218): `even_prime_mem_selmerGroup₂`.
  - Section 3, Lemma 3.4 (, lines 219–227): `one_q_mem_selmerGroup₂`.
-/

public section

namespace Papers.arxiv_2301_08099

open WeierstrassCurve PaperLib.WeierstrassCurve NumberField IsDedekindDomain

/-! ### Finite-field conic points, $p$-adic helpers, and global-to-local assembly -/

private lemma zmod_two_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

private lemma zmod_three_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  rw [Ne, ← Nat.cast_three, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)

private lemma zmod_card_le_two_mul_image_sq {l : ℕ} [Fact l.Prime]
    (g : ZMod l → ZMod l) (hg : ∀ x y : ZMod l, g x = g y → x = y ∨ x = -y) :
    l ≤ 2 * (Finset.univ.image g).card := by
  have hcard := Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset (ZMod l)))
    (t := Finset.univ.image g) (f := g) (n := 2) (fun _ hx ↦ Finset.mem_image_of_mem g hx)
    (fun u hu ↦ by
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hu
      refine (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      exact hg x x₀ hx)
  simpa [ZMod.card, mul_comm] using hcard

/-- Over `ZMod l` (`l` odd prime), for any `a ≠ 0` and `c : ZMod l`, there exist `x, y : ZMod l`
satisfying `a * x^2 - y^2 = c` (by pigeonhole on square values). -/
private lemma zmod_exists_sq_sub_sq_eq {l : ℕ} [hp : Fact l.Prime] (hl2 : l ≠ 2)
    {a : ZMod l} (ha : a ≠ 0) (c : ZMod l) : ∃ x y : ZMod l, a * x ^ 2 - y ^ 2 = c := by
  let S₁ := Finset.univ.image (fun x : ZMod l ↦ a * x ^ 2)
  let S₂ := Finset.univ.image (fun y : ZMod l ↦ c + y ^ 2)
  have h1 : l ≤ 2 * S₁.card := zmod_card_le_two_mul_image_sq (fun x : ZMod l ↦ a * x ^ 2)
    (fun x y hxy ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha hxy))
  have h2 : l ≤ 2 * S₂.card := zmod_card_le_two_mul_image_sq (fun y : ZMod l ↦ c + y ^ 2)
    (fun x y hxy ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel hxy))
  have hodd : l % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hl2)
  have hinter : (S₁ ∩ S₂).Nonempty := by
    rw [← Finset.card_pos]
    have hunion : (S₁ ∪ S₂).card ≤ l := by simpa [ZMod.card] using Finset.card_le_univ (S₁ ∪ S₂)
    have hsum := Finset.card_union_add_card_inter S₁ S₂
    omega
  obtain ⟨u, hu⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hu
  obtain ⟨⟨x, -, hxu⟩, ⟨y, -, hyu⟩⟩ := hu
  exact ⟨x, y, by linear_combination hxu - hyu⟩

/-- Over `ZMod l` (`l` odd prime) with `a ≠ 0`, there exist `x, y : ZMod l` with `x ≠ 0`
satisfying `a * x^2 - y^2 = 1`. -/
private lemma zmod_exists_nonzero_sq_sub_sq_eq_one {l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2)
    {a : ZMod l} (ha : a ≠ 0) : ∃ x y : ZMod l, x ≠ 0 ∧ a * x ^ 2 - y ^ 2 = 1 := by
  by_cases ha1 : a = 1
  · exact ⟨1, 0, one_ne_zero, by rw [ha1]; ring⟩
  · obtain ⟨x, y, hxy⟩ := zmod_exists_sq_sub_sq_eq hl2 ha 1
    by_cases hx0 : x = 0
    · simp only [hx0, sq, mul_zero, zero_sub] at hxy
      obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod l) := ⟨y, by rw [← neg_neg (y * y), hxy]⟩
      have hi0 : i ≠ 0 := by rintro rfl; simp at hi
      have hne1 : a - 1 ^ 2 ≠ 0 := by simpa [sub_eq_zero] using ha1
      refine ⟨i * (2 * 1 * (a - 1 ^ 2)⁻¹), i * ((a + 1 ^ 2) * (a - 1 ^ 2)⁻¹),
        mul_ne_zero hi0 (mul_ne_zero (mul_ne_zero (zmod_two_ne_zero hl2) one_ne_zero)
          (inv_ne_zero hne1)), ?_⟩
      calc a * (i * (2 * 1 * (a - 1 ^ 2)⁻¹)) ^ 2 - (i * ((a + 1 ^ 2) * (a - 1 ^ 2)⁻¹)) ^ 2 =
              (i * i) * (-1) * ((a - 1 ^ 2) ^ 2 * ((a - 1 ^ 2)⁻¹) ^ 2) := by ring
        _ = (-1) * (-1) * (((a - 1 ^ 2) * (a - 1 ^ 2)⁻¹) ^ 2) := by rw [← hi]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hne1]; ring
    · exact ⟨x, y, hx0, hxy⟩

/-- Over `ℚ_[l]` (`l` odd prime) with `l ∤ d` (`d : ℤ`), there exist `z₁, z₂ : ℚ_[l]` with
`‖z₁‖ = 1` and `d * z₁^2 - z₂^2 = 1`. -/
private lemma padic_exists_unit_sq_sub_sq_one {l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2)
    {d : ℤ} (hld : ¬ (l : ℤ) ∣ d) :
    ∃ z₁ z₂ : ℚ_[l], ‖z₁‖ = 1 ∧ (d : ℚ_[l]) * z₁ ^ 2 - z₂ ^ 2 = 1 := by
  have hd0 : (d : ZMod l) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨x₁, x₂, hx₁0, hxy⟩ := zmod_exists_nonzero_sq_sub_sq_eq_one hl2 hd0
  have hx₁_val_pos : 0 < x₁.val := Nat.pos_of_ne_zero fun h0 ↦
    hx₁0 ((ZMod.natCast_zmod_val x₁).symm.trans (by simp [h0]))
  have hz₁_norm : ‖(x₁.val : ℚ_[l])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd
    (Int.ofNat_dvd.not.mpr (Nat.not_dvd_of_pos_of_lt hx₁_val_pos (ZMod.val_lt x₁)))
  by_cases hx₂0 : x₂ = 0
  · simp only [hx₂0, sq, mul_zero, sub_zero] at hxy
    have hdsq : IsSquare (d : ZMod l) := ⟨x₁⁻¹, by
      calc (d : ZMod l) = ((d : ZMod l) * (x₁ * x₁)) * (x₁⁻¹ * x₁⁻¹) := by field_simp [hx₁0]
        _ = x₁⁻¹ * x₁⁻¹ := by rw [hxy, one_mul]⟩
    obtain ⟨u, hu⟩ := isSquare_padic_of_odd_prime_intCast hl2 hd0 hdsq
    have hu_norm : ‖u‖ = 1 := by
      have hd_norm : ‖(d : ℚ_[l])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hld
      rw [hu, norm_mul, ← sq] at hd_norm
      nlinarith [norm_nonneg u]
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    refine ⟨u⁻¹, 0, by rw [norm_inv, hu_norm, inv_one], ?_⟩
    rw [hu, sq, sq]; field_simp [hu0]; ring
  · let m : ℤ := d * (x₁.val : ℤ) ^ 2 - 1
    have hm_mod : (m : ZMod l) = x₂ ^ 2 := by
      simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_one]
      linear_combination hxy
    obtain ⟨z₂, hz₂⟩ := isSquare_padic_of_odd_prime_intCast hl2
      (by rw [hm_mod]; exact pow_ne_zero 2 hx₂0) ⟨x₂, by simpa [sq] using hm_mod⟩
    refine ⟨(x₁.val : ℚ_[l]), z₂, hz₁_norm, ?_⟩
    have hm_q : (m : ℚ_[l]) = (d : ℚ_[l]) * (x₁.val : ℚ_[l]) ^ 2 - 1 := by simp [m]
    rw [hz₂, ← sq] at hm_q
    linear_combination -hm_q

private lemma exists_heronianHomogSol {K : Type*} [Field K] {n b₁ b₂ : ℕ} (z₁ z₂ z₃ : K)
    (h1 : (b₁ : K) * z₁ ^ 2 - (b₂ : K) * z₂ ^ 2 = 1)
    (h2 : (b₁ : K) * z₁ ^ 2 - (b₁ : K) * (b₂ : K) * z₃ ^ 2 = -(n : K) ^ 2) :
    ∃ z₁ z₂ z₃ : K, SplitCubicHomogSol (0 : K) 1 (-(n : K) ^ 2) b₁ b₂ z₁ z₂ z₃ :=
  ⟨z₁, z₂, z₃, (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mpr ⟨by simpa using h1, by simpa using h2⟩⟩

/-- Over `ℝ`, `SplitCubicHomogSol 0 1 (-(n : ℝ)^2) b₁ b₂` is solvable for all positive integers
`b₁, b₂ ≥ 1`. -/
private lemma exists_splitCubicHomogSol_real_of_nat_pos (n : ℕ) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ z₁ z₂ z₃ : ℝ, SplitCubicHomogSol (0 : ℝ) 1 (-(n : ℝ) ^ 2) b₁ b₂ z₁ z₂ z₃ := by
  have hb₁1 : (1 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hb₂1 : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hb₁pos : (0 : ℝ) < b₁ := by positivity
  have hb₂pos : (0 : ℝ) < b₂ := by positivity
  let z₃ : ℝ := (n : ℝ) + 2
  have hz₃_sq : (n : ℝ) ^ 2 + 4 ≤ z₃ ^ 2 := by
    have : z₃ ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) + 4 := by simp only [z₃]; ring
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_ge : 4 ≤ (b₂ : ℝ) * z₃ ^ 2 - (n : ℝ) ^ 2 / (b₁ : ℝ) := by
    linarith [div_le_self (sq_nonneg (n : ℝ)) hb₁1, le_mul_of_one_le_left (sq_nonneg z₃) hb₂1]
  let z₁ : ℝ := Real.sqrt ((b₂ : ℝ) * z₃ ^ 2 - (n : ℝ) ^ 2 / (b₁ : ℝ))
  have hz₁_sq : z₁ ^ 2 = (b₂ : ℝ) * z₃ ^ 2 - (n : ℝ) ^ 2 / (b₁ : ℝ) := Real.sq_sqrt (by linarith)
  have h2_ge : 0 ≤ ((b₁ : ℝ) * z₁ ^ 2 - 1) / (b₂ : ℝ) := by
    have : 4 ≤ (b₁ : ℝ) * z₁ ^ 2 := by nlinarith
    exact div_nonneg (by linarith) hb₂pos.le
  let z₂ : ℝ := Real.sqrt (((b₁ : ℝ) * z₁ ^ 2 - 1) / (b₂ : ℝ))
  have hz₂_sq : z₂ ^ 2 = ((b₁ : ℝ) * z₁ ^ 2 - 1) / (b₂ : ℝ) := Real.sq_sqrt h2_ge
  refine exists_heronianHomogSol z₁ z₂ z₃ ?_ ?_
  · rw [hz₂_sq, mul_div_cancel₀ _ hb₂pos.ne']; ring
  · rw [hz₁_sq, mul_sub, mul_div_cancel₀ _ hb₁pos.ne']; ring

/-- **Global-to-local assembly**: if positive integers `b₁, b₂ ≥ 1` have all prime divisors in
`{2} ∪ {l | l ∣ n} ∪ {l | l ∣ n^2 + 1}` and admit `ℚ_[l]`-solutions to the Heronian
homogeneous space for every prime `l` dividing `2 * n * (n^2 + 1)`, then `[b₁, b₂]` belongs to
`heronianSelmerGroup n hn`. -/
theorem mem_selmerGroup₂_of_padic_sols {n : ℕ} (hn : n ≠ 0) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsupp : ∀ l : ℕ, l.Prime → (l ∣ b₁ ∨ l ∣ b₂) → l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1)
    (hpadic : ∀ l : ℕ, [Fact l.Prime] → (l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1) →
      ∃ z₁ z₂ z₃ : ℚ_[l], SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) b₁ b₂ z₁ z₂ z₃) :
    heronianPair n hn (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne') ∈
      heronianSelmerGroup n hn := by
  have hnsq : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hn)
  have hcast_n : -(n : ℚ) ^ 2 = ((-((n : ℤ) ^ 2) : ℤ) : ℚ) := by push_cast; ring
  have hr := heronianCurve_roots_ne hn
  have : (splitCubic (0 : ℚ) 1 (-(n : ℚ) ^ 2)).toAffine.IsElliptic :=
    isElliptic_splitCubic_of_ne (by simp) hr.1 hr.2.1 hr.2.2
  rw [heronianSelmerGroup_def, heronianPair_def]
  refine (Affine.mem_selmerGroup₂_iff _ (𝓞 ℚ) (fun w : InfinitePlace ℚ ↦ w.Completion)).mpr
    ⟨?_, ?_, ?_⟩
  · exact normM_splitCubicPair (0 : ℚ) 1 (-(n : ℚ) ^ 2) (by simp) hr.1 hr.2.1 hr.2.2
      (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne')
  · intro v
    let l := Rat.HeightOneSpectrum.natGenerator v
    have hl : l.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
    have : Fact l.Prime := ⟨hl⟩
    by_cases hbad : l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1
    · rw [mem_localCondition_adicCompletion_iff_padic (0 : ℚ) 1 (-(n : ℚ) ^ 2) hr.1 hr.2.1 hr.2.2
        (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne') v rfl]
      simpa using hpadic l hbad
    · push Not at hbad
      rcases hbad with ⟨hl2, hln, hln21⟩
      have hlb1 : ¬ (l : ℤ) ∣ (b₁ : ℤ) := fun h ↦
        (hsupp l hl (Or.inl (Int.ofNat_dvd.mp h))).elim hl2 (fun h' ↦ h'.elim hln hln21)
      have hlb2 : ¬ (l : ℤ) ∣ (b₂ : ℤ) := fun h ↦
        (hsupp l hl (Or.inr (Int.ofNat_dvd.mp h))).elim hl2 (fun h' ↦ h'.elim hln hln21)
      have hnot := mem_localCondition_adicCompletion_of_not_dvd (0 : ℤ) 1 (-((n : ℤ) ^ 2))
        (by norm_num) (by linarith) (by linarith)
        (Int.natCast_ne_zero.mpr hb₁.ne') (Int.natCast_ne_zero.mpr hb₂.ne') v hl2
        (fun h ↦ hl.not_dvd_one (Int.ofNat_dvd.mp (by simpa using h)))
        (fun h ↦ hln21 (Int.ofNat_dvd.mp (by rwa [show (1 : ℤ) - -((n : ℤ) ^ 2) =
          ((n ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring] at h)))
        (fun h ↦ hln (hl.dvd_of_dvd_pow (Int.ofNat_dvd.mp (dvd_neg.mp (by simpa using h)))))
        hlb1 hlb2
      have hcongr : ∀ (x : ℚ) (hx1 : (0 : ℚ) ≠ x) (hx2 : (1 : ℚ) ≠ x)
          (hell : (splitCubic (0 : ℚ) 1 x).toAffine.IsElliptic),
          x = ((-((n : ℤ) ^ 2) : ℤ) : ℚ) →
          splitCubicPair (0 : ℚ) 1 x (by simp) hr.1 hx1 hx2
            (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne') ∈
            @Affine.localCondition ℚ _ (splitCubic (0 : ℚ) 1 x).toAffine
              (v.adicCompletion ℚ) _ _ hell _ := by
        rintro _ _ _ _ rfl; exact hnot
      exact hcongr (-(n : ℚ) ^ 2) hr.2.1 hr.2.2 _ hcast_n
  · intro w
    rw [mem_localCondition_infinitePlace_iff_real (0 : ℚ) 1 (-(n : ℚ) ^ 2) hr.1 hr.2.1 hr.2.2
      (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne') w]
    simpa using exists_splitCubicHomogSol_real_of_nat_pos n hb₁ hb₂

/-! ### Shared arithmetic and $p$-adic local-solvability helpers -/

private lemma odd_sq_add_one_two_mul_q_props {n q : ℕ} (hodd : Odd n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q) :
    q % 4 = 1 ∧ q ≠ 2 ∧ 5 ≤ q ∧ ¬ q ∣ n ∧
      (∀ l : ℕ, l.Prime → l ∣ n ^ 2 + 1 → l = 2 ∨ l = q) := by
  have hq_mod4 : q % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hodd
    obtain ⟨m, hm⟩ : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    have h1 : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k * (k + 1)) + 1) := by ring
    omega
  have hq2 : q ≠ 2 := by omega
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hqn : ¬ q ∣ n := fun h ↦
    hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow h (by norm_num : 2 ≠ 0))).mpr ⟨2, by linarith⟩)
  refine ⟨hq_mod4, hq2, hq5, hqn, fun l hl hl_dvd ↦ ?_⟩
  rw [hq_eq] at hl_dvd
  exact (hl.dvd_mul.mp hl_dvd).imp
    (fun h2 ↦ (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2)
    (fun hq' ↦ (Nat.prime_dvd_prime_iff_eq hl hq).mp hq')

private lemma even_sq_add_one_q_props {n q : ℕ} (hn : n ≠ 0) (heven : Even n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = q) :
    q ≠ 2 ∧ 5 ≤ q ∧ ¬ q ∣ n ∧ (∀ l : ℕ, l.Prime → l ∣ n ^ 2 + 1 → l = q) := by
  have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := heven; omega
  have hq5 : 5 ≤ q := by nlinarith
  have hq2 : q ≠ 2 := by omega
  have hqn : ¬ q ∣ n := fun h ↦
    hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow h (by norm_num : 2 ≠ 0))).mpr ⟨1, by omega⟩)
  exact ⟨hq2, hq5, hqn, fun l hl hl_dvd ↦
    (Nat.prime_dvd_prime_iff_eq hl hq).mp (hq_eq ▸ hl_dvd)⟩

private lemma prime_dvd_support_of_dvd_n {n d : ℕ} (hdn : d ∣ n) :
    ∀ l : ℕ, l.Prime → (l ∣ d ∨ l ∣ 1) → l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1 := by
  intro l hl hld
  rcases hld with hld | hl1
  · exact Or.inr (Or.inl (hld.trans hdn))
  · exact absurd hl1 hl.not_dvd_one

/-- For an odd prime `p ∣ n` with `p % 8 ∈ {1, 5}` and `n^2 + 1 = 2 * q`, `p` is a square
modulo `q` if and only if `p % 8 = 1`. -/
private lemma isSquare_zmod_q_iff_mod_eight_eq_one {n q p : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (hq2 : q ≠ 2) (hq_eq : n ^ 2 + 1 = 2 * q) (hpn : p ∣ n)
    (hp_mod8 : p % 8 = 1 ∨ p % 8 = 5) :
    IsSquare (p : ZMod q) ↔ p % 8 = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_mod4 : p % 4 = 1 := by rcases hp_mod8 with h1 | h5 <;> omega
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have h2q : (2 : ZMod p) * (q : ZMod p) = 1 := by
    have hcast : ((n ^ 2 + 1 : ℕ) : ZMod p) = ((2 * q : ℕ) : ZMod p) := congrArg Nat.cast hq_eq
    push_cast at hcast; rw [hn0] at hcast; linear_combination -hcast
  have hq_iff_2 : IsSquare (q : ZMod p) ↔ IsSquare (2 : ZMod p) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      have hw0 : w ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hw; rw [hw, mul_zero] at h2q; exact zero_ne_one h2q
      exact ⟨w⁻¹, by
        calc (2 : ZMod p) = ((2 : ZMod p) * (q : ZMod p)) * (w⁻¹) ^ 2 := by
              rw [hw, sq]; field_simp [hw0]
          _ = w⁻¹ * w⁻¹ := by rw [h2q, one_mul, sq]⟩
    · rintro ⟨w, hw⟩
      have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hw; exact zmod_two_ne_zero hp2 hw
      exact ⟨w⁻¹, by
        calc (q : ZMod p) = ((2 : ZMod p) * (q : ZMod p)) * (w⁻¹) ^ 2 := by
              rw [hw, sq]; field_simp [hw0]
          _ = w⁻¹ * w⁻¹ := by rw [h2q, one_mul, sq]⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp_mod4 hq2, hq_iff_2,
    ZMod.exists_sq_eq_two_iff hp2]
  omega

/-- Local solvability at `l = 2` for both `(d, 1)` and `(1, d)` whenever `d % 8 = 1`. -/
private lemma padic_two_sol_symm_of_mod_eight_eq_one (n : ℕ) {d : ℕ} (hd_mod8 : d % 8 = 1) :
    (∃ z₁ z₂ z₃ : ℚ_[2],
      SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(n : ℚ_[2]) ^ 2) d (1 : ℕ) z₁ z₂ z₃) ∧
    (∃ z₁ z₂ z₃ : ℚ_[2],
      SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(n : ℚ_[2]) ^ 2) (1 : ℕ) d z₁ z₂ z₃) := by
  obtain ⟨u, hu⟩ := isSquare_padic_two_of_intCast_mod_eight (a := (d : ℤ)) (by omega)
  obtain ⟨w₂, hw₂⟩ := isSquare_padic_two_of_intCast_mod_eight (a := -15) (by norm_num)
  obtain ⟨w₃, hw₃⟩ := isSquare_padic_two_of_intCast_mod_eight (a := 1 + 16 * (n : ℤ) ^ 2) (by omega)
  push_cast at hu
  have hu0 : u ≠ 0 := by rintro rfl; simp only [mul_zero, Nat.cast_eq_zero] at hu; omega
  have h2eq : w₂ ^ 2 = (-15 : ℚ_[2]) := by simpa [sq, eq_comm] using hw₂
  have h3eq : w₃ ^ 2 = 1 + 16 * (n : ℚ_[2]) ^ 2 := by simpa [sq, eq_comm] using hw₃
  refine ⟨exists_heronianHomogSol ((4 * u)⁻¹) (w₂ / 4) (w₃ / (4 * u)) ?_ ?_,
    exists_heronianHomogSol (1 / 4) (w₂ / (4 * u)) (w₃ / (4 * u)) ?_ ?_⟩
  · rw [hu]; push_cast; field_simp [hu0]; rw [h2eq]; ring
  · rw [hu]; push_cast; field_simp [hu0]; rw [h3eq]; ring
  · rw [hu]; push_cast; field_simp [hu0]; rw [h2eq]; ring
  · rw [hu]; push_cast; field_simp [hu0]; rw [h3eq]; ring

/-- Local solvability at an odd prime `l` for `(d, 1)` when `l % 4 = 1`, `l ∣ d`, and `d ∣ n`. -/
private lemma padic_odd_sol_of_dvd_of_dvd_n {n d l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2)
    (hl_mod4 : l % 4 = 1) (hld : l ∣ d) (hdn : d ∣ n) :
    ∃ z₁ z₂ z₃ : ℚ_[l],
      SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) d (1 : ℕ) z₁ z₂ z₃ := by
  have hd0 : (d : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff d l).mpr hld
  have hdm1_mod : (((d : ℤ) - 1 : ℤ) : ZMod l) = -1 := by
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, hd0, zero_sub]
  obtain ⟨w₂, hw₂⟩ := isSquare_padic_of_odd_prime_intCast hl2
    (by rw [hdm1_mod]; exact neg_ne_zero.mpr one_ne_zero)
    (by rw [hdm1_mod]; exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  obtain ⟨c, rfl⟩ := hdn
  have h1dc_mod : ((1 + (d : ℤ) * (c : ℤ) ^ 2 : ℤ) : ZMod l) = 1 := by
    push_cast; rw [hd0]; ring
  obtain ⟨w₃, hw₃⟩ := isSquare_padic_of_odd_prime_intCast hl2
    (by rw [h1dc_mod]; exact one_ne_zero) (by rw [h1dc_mod]; exact ⟨1, by ring⟩)
  have h2eq : w₂ ^ 2 = (d : ℚ_[l]) - 1 := by simpa [sq, eq_comm] using hw₂
  have h3eq : w₃ ^ 2 = 1 + (d : ℚ_[l]) * (c : ℚ_[l]) ^ 2 := by simpa [sq, eq_comm] using hw₃
  refine exists_heronianHomogSol 1 w₂ w₃ ?_ ?_
  · push_cast; rw [h2eq]; ring
  · push_cast; rw [h3eq]; ring

/-- Local solvability at an odd prime `l` for `(d, 1)` when `l ∣ n` and `l ∤ d` (`d > 0`). -/
private lemma padic_odd_sol_of_dvd_n_of_not_dvd {n d l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2)
    (hd : 0 < d) (hln : l ∣ n) (hld : ¬ l ∣ d) :
    ∃ z₁ z₂ z₃ : ℚ_[l],
      SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) d (1 : ℕ) z₁ z₂ z₃ := by
  obtain ⟨z₁, z₂, hz₁_norm, hz12⟩ :=
    padic_exists_unit_sq_sub_sq_one hl2 (Int.ofNat_dvd.not.mpr hld)
  obtain ⟨m, rfl⟩ := hln
  let u₁ : ℤ_[l] := Padic.lift z₁ hz₁_norm.le
  have hu₁_not_max : u₁ ∉ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [IsLocalRing.notMem_maximalIdeal, PadicInt.isUnit_iff, PadicInt.norm_def]
    simpa [u₁] using hz₁_norm
  have hu₁_mod0 : PadicInt.toZMod u₁ ≠ 0 := by
    intro h0; rw [← RingHom.mem_ker, PadicInt.ker_toZMod] at h0; exact hu₁_not_max h0
  have hd_unit : IsUnit (d : ℤ_[l]) :=
    PadicInt.isUnit_iff.mpr (padic_norm_intCast_eq_one_of_not_dvd (Int.ofNat_dvd.not.mpr hld))
  let val₃ : ℤ_[l] :=
    u₁ ^ 2 + (l : ℤ_[l]) ^ 2 * (m : ℤ_[l]) ^ 2 * ((hd_unit.unit⁻¹ : ℤ_[l]ˣ) : ℤ_[l])
  have hval₃_mod : PadicInt.toZMod val₃ = (PadicInt.toZMod u₁) ^ 2 := by
    have hlz : PadicInt.toZMod (l : ℤ_[l]) = 0 := by simp
    simp [val₃, hlz]
  obtain ⟨z₃, hz₃⟩ := isSquare_padic_of_odd_prime_of_isSquare_toZMod hl2 val₃
    (by rw [hval₃_mod]; exact pow_ne_zero 2 hu₁_mod0)
    ⟨PadicInt.toZMod u₁, by simpa [sq] using hval₃_mod⟩
  have hd0_q : (d : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hval₃_q : (val₃ : ℚ_[l]) = z₁ ^ 2 + ((l * m : ℕ) : ℚ_[l]) ^ 2 / (d : ℚ_[l]) := by
    have hinv : (((hd_unit.unit⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = (d : ℚ_[l])⁻¹ :=
      mul_left_cancel₀ hd0_q ((congrArg (algebraMap ℤ_[l] ℚ_[l]) hd_unit.mul_val_inv).trans
        (mul_inv_cancel₀ hd0_q).symm)
    change z₁ ^ 2 + (l : ℚ_[l]) ^ 2 * (m : ℚ_[l]) ^ 2 *
      (((hd_unit.unit⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) =
      z₁ ^ 2 + ((l * m : ℕ) : ℚ_[l]) ^ 2 / (d : ℚ_[l])
    rw [hinv]; push_cast; ring
  refine exists_heronianHomogSol z₁ z₂ z₃ (by simpa using hz12) ?_
  have h3eq : z₃ ^ 2 = z₁ ^ 2 + ((l * m : ℕ) : ℚ_[l]) ^ 2 / (d : ℚ_[l]) := by
    rw [sq, ← hz₃, hval₃_q]
  field_simp [hd0_q]; rw [h3eq]; field_simp [hd0_q]; push_cast; ring

/-- Local solvability at `l = q` for `(d, 1)` when `n^2 + 1 = k * q` and `d` is a nonzero square
modulo `q`. -/
private lemma padic_q_sol_of_isSquare {n q d : ℕ} (k : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hq_eq : n ^ 2 + 1 = k * q) (hd_pos : 0 < d) (hd0_mod : (d : ZMod q) ≠ 0)
    (hd_sq_q : IsSquare (d : ZMod q)) :
    ∃ z₁ z₂ z₃ : ℚ_[q],
      SplitCubicHomogSol (0 : ℚ_[q]) 1 (-(n : ℚ_[q]) ^ 2) d (1 : ℕ) z₁ z₂ z₃ := by
  obtain ⟨u, hu⟩ := isSquare_padic_of_odd_prime_intCast (p := q) (a := (d : ℤ))
    hq2 (by simpa using hd0_mod) (by simpa using hd_sq_q)
  push_cast at hu
  have hu0 : u ≠ 0 := by
    rintro rfl; simp only [mul_zero, Nat.cast_eq_zero] at hu; exact hd_pos.ne' hu
  have h9_mod : ((9 + 16 * (k : ℤ) * (q : ℤ) : ℤ) : ZMod q) = 3 ^ 2 := by
    simp only [Int.cast_add, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, add_zero]
    norm_num
  obtain ⟨w₃, hw₃⟩ := isSquare_padic_of_odd_prime_intCast (p := q) hq2
    (by rw [h9_mod]; exact pow_ne_zero 2 (zmod_three_ne_zero hq3))
    ⟨3, by simpa [sq] using h9_mod⟩
  have h3eq : w₃ ^ 2 = 9 + 16 * (k : ℚ_[q]) * (q : ℚ_[q]) := by simpa [sq, eq_comm] using hw₃
  have hkq : (k : ℚ_[q]) * (q : ℚ_[q]) = (n : ℚ_[q]) ^ 2 + 1 := by
    have hcast : ((n ^ 2 + 1 : ℕ) : ℚ_[q]) = ((k * q : ℕ) : ℚ_[q]) := congrArg Nat.cast hq_eq
    push_cast at hcast; exact hcast.symm
  refine exists_heronianHomogSol ((5 / 4 : ℚ_[q]) * u⁻¹) (3 / 4 : ℚ_[q]) (w₃ * (4 * u)⁻¹) ?_ ?_
  · rw [hu]; push_cast; field_simp [hu0]; ring
  · rw [hu]; push_cast; field_simp [hu0]; rw [h3eq]; linear_combination -16 * hkq

/-! ### Lemma 3.1 and Lemma 3.2: `(d, 1)` for odd $n$ -/

/-- Local solvability at all finite places for `(d, 1)` when `n` is odd with `n^2 + 1 = 2 * q`
(`q` prime), `d ∣ n`, `d % 8 = 1`, all prime factors of `d` are `1, 5 (mod 8)`, and
`IsSquare (d : ZMod q)`. -/
private lemma padic_sol_dvd_one_mod_eight_of_odd {n q d : ℕ} (hodd : Odd n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q) (hd_dvd : d ∣ n) (hd_mod8 : d % 8 = 1)
    (hd_prime : ∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1 ∨ p % 8 = 5)
    (hd_sq_q : IsSquare (d : ZMod q)) (l : ℕ) [hp : Fact l.Prime]
    (hl_bad : l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1) :
    ∃ z₁ z₂ z₃ : ℚ_[l],
      SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) d (1 : ℕ) z₁ z₂ z₃ := by
  obtain ⟨_, hq2, hq5, hqn, hq_divs⟩ := odd_sq_add_one_two_mul_q_props hodd hq hq_eq
  have hd_pos : 0 < d := by omega
  by_cases hl2 : l = 2
  · subst hl2; exact (padic_two_sol_symm_of_mod_eight_eq_one n hd_mod8).1
  · have hl_case : l ∣ n ∨ l = q := by
      rcases hl_bad with h2 | hln | hln21
      · exact absurd h2 hl2
      · exact Or.inl hln
      · exact Or.inr ((hq_divs l hp.out hln21).resolve_left hl2)
    rcases hl_case with hln | hlq
    · by_cases hld : l ∣ d
      · have hl_mod4 : l % 4 = 1 := by rcases hd_prime l hp.out hld with h1 | h5 <;> omega
        exact padic_odd_sol_of_dvd_of_dvd_n hl2 hl_mod4 hld hd_dvd
      · exact padic_odd_sol_of_dvd_n_of_not_dvd hl2 hd_pos hln hld
    · subst l
      have hd0_mod : (d : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hqd ↦ hqn (hqd.trans hd_dvd)
      exact padic_q_sol_of_isSquare 2 hq2 (by omega) hq_eq hd_pos hd0_mod hd_sq_q

/-- **Lemma 3.1 (, lines 199–207)**: for a nonzero odd integer $n$ with
$n^2 + 1 = 2q$ ($q$ prime), every prime factor $p \mid n$ satisfying $p \equiv 1 \pmod 8$ gives an
element $(p, 1) \in S^{(2)}(E_n/\mathbb{Q})$. -/
theorem prime_one_mod_eight_mem_selmerGroup₂ {n q p : ℕ} (hn : n ≠ 0)
    (hodd : Odd n) (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q)
    (hp : p.Prime) (hpn : p ∣ n) (hp_mod8 : p % 8 = 1) :
    heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero ∈
      heronianSelmerGroup n hn := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, hq2, _, _, _⟩ := odd_sq_add_one_two_mul_q_props hodd hq hq_eq
  have hp_sq_q : IsSquare (p : ZMod q) :=
    (isSquare_zmod_q_iff_mod_eight_eq_one hq2 hq_eq hpn (Or.inl hp_mod8)).mpr hp_mod8
  exact mem_selmerGroup₂_of_padic_sols hn hp.pos Nat.one_pos
    (prime_dvd_support_of_dvd_n hpn) fun l _ hl_bad ↦
      padic_sol_dvd_one_mod_eight_of_odd hodd hq hq_eq hpn hp_mod8
        (fun r hr hrp ↦ Or.inl (((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp) ▸ hp_mod8))
        hp_sq_q l hl_bad

/-- **Lemma 3.2 (, lines 208–211)**: for a nonzero odd integer $n$ with
$n^2 + 1 = 2q$ ($q$ prime), any two prime factors $p_1, p_2 \mid n$ satisfying
$p_1 \equiv p_2 \equiv 5 \pmod 8$ give an element $(p_1 p_2, 1) \in S^{(2)}(E_n/\mathbb{Q})$. -/
theorem prime_mul_five_mod_eight_mem_selmerGroup₂ {n q p₁ p₂ : ℕ} (hn : n ≠ 0)
    (hodd : Odd n) (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q)
    (hp₁ : p₁.Prime) (hp₁n : p₁ ∣ n) (hp₁_mod8 : p₁ % 8 = 5)
    (hp₂ : p₂.Prime) (hp₂n : p₂ ∣ n) (hp₂_mod8 : p₂ % 8 = 5) :
    heronianPair n hn (Nat.cast_ne_zero.mpr (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)) one_ne_zero ∈
      heronianSelmerGroup n hn := by
  by_cases hp12 : p₁ = p₂
  · subst hp12
    have h1 : heronianPair n hn
        (Nat.cast_ne_zero.mpr (mul_ne_zero hp₁.ne_zero hp₁.ne_zero)) one_ne_zero = 1 := by
      rw [heronianPair_eq_one_iff]
      exact ⟨⟨(p₁ : ℚ), by push_cast; ring⟩, ⟨1, by ring⟩⟩
    rw [h1]
    exact Subgroup.one_mem _
  · have : Fact p₁.Prime := ⟨hp₁⟩
    have : Fact p₂.Prime := ⟨hp₂⟩
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨_, hq2, _, hqn, _⟩ := odd_sq_add_one_two_mul_q_props hodd hq hq_eq
    have hd_dvd : p₁ * p₂ ∣ n :=
      ((Nat.coprime_primes hp₁ hp₂).mpr hp12).mul_dvd_of_dvd_of_dvd hp₁n hp₂n
    have hd_mod8 : (p₁ * p₂) % 8 = 1 := by rw [Nat.mul_mod, hp₁_mod8, hp₂_mod8]
    have hnot_sq₁ : ¬ IsSquare (p₁ : ZMod q) := by
      rw [isSquare_zmod_q_iff_mod_eight_eq_one hq2 hq_eq hp₁n (Or.inr hp₁_mod8)]; omega
    have hnot_sq₂ : ¬ IsSquare (p₂ : ZMod q) := by
      rw [isSquare_zmod_q_iff_mod_eight_eq_one hq2 hq_eq hp₂n (Or.inr hp₂_mod8)]; omega
    have hd0_mod : ((p₁ * p₂ : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hqd ↦ hqn (hqd.trans hd_dvd)
    have hd_sq_q : IsSquare ((p₁ * p₂ : ℕ) : ZMod q) := by
      have hd_leg : legendreSym q ((p₁ * p₂ : ℕ) : ℤ) = 1 := by
        rw [Nat.cast_mul, legendreSym.mul,
          (legendreSym.eq_neg_one_iff q).mpr (by simpa using hnot_sq₁),
          (legendreSym.eq_neg_one_iff q).mpr (by simpa using hnot_sq₂)]
        norm_num
      exact (legendreSym.eq_one_iff' q (by exact_mod_cast hd0_mod)).mp hd_leg
    exact mem_selmerGroup₂_of_padic_sols hn (mul_pos hp₁.pos hp₂.pos) Nat.one_pos
      (prime_dvd_support_of_dvd_n hd_dvd) fun l _ hl_bad ↦
        padic_sol_dvd_one_mod_eight_of_odd hodd hq hq_eq hd_dvd hd_mod8
          (fun r hr hrp ↦ (hr.dvd_mul.mp hrp).elim
            (fun h1 ↦ Or.inr (((Nat.prime_dvd_prime_iff_eq hr hp₁).mp h1) ▸ hp₁_mod8))
            (fun h2 ↦ Or.inr (((Nat.prime_dvd_prime_iff_eq hr hp₂).mp h2) ▸ hp₂_mod8)))
          hd_sq_q l hl_bad

/-! ### Lemma 3.3: `(p, 1)` for even $n$ -/

/-- Local solvability at `l = 2` for `(p, 1)` when `n` is even and `p % 8 = 5`. -/
private lemma padic_two_sol_even_of_mod_eight_eq_five {n p : ℕ} (heven : Even n)
    (hp : p.Prime) (hp5 : p % 8 = 5) :
    ∃ z₁ z₂ z₃ : ℚ_[2],
      SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(n : ℚ_[2]) ^ 2) p (1 : ℕ) z₁ z₂ z₃ := by
  obtain ⟨k, rfl⟩ := heven
  have hmod_w3 : ((p : ℤ) ^ 2 + 4 * (p : ℤ) * ((k + k : ℕ) : ℤ) ^ 2) % 8 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 8 * m + 5 := ⟨(p : ℤ) / 8, by omega⟩
    have hsq8 : ((p : ℤ) ^ 2 + 4 * (p : ℤ) * ((k + k : ℕ) : ℤ) ^ 2) =
        8 * (8 * m ^ 2 + 10 * m + 3 + 2 * (8 * m + 5) * (k : ℤ) ^ 2) + 1 := by
      rw [hm]; push_cast; ring
    omega
  obtain ⟨w₂, hw₂⟩ := isSquare_padic_two_of_intCast_mod_eight (a := (p : ℤ) - 4) (by omega)
  obtain ⟨w₃, hw₃⟩ := isSquare_padic_two_of_intCast_mod_eight
    (a := (p : ℤ) ^ 2 + 4 * (p : ℤ) * ((k + k : ℕ) : ℤ) ^ 2) hmod_w3
  have hp0_2 : (p : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2eq : w₂ ^ 2 = (p : ℚ_[2]) - 4 := by simpa [sq, eq_comm] using hw₂
  have h3eq : w₃ ^ 2 = (p : ℚ_[2]) ^ 2 + 4 * (p : ℚ_[2]) * ((k + k : ℕ) : ℚ_[2]) ^ 2 := by
    simpa [sq, eq_comm] using hw₃
  refine exists_heronianHomogSol (1 / 2) (w₂ / 2) (w₃ / (2 * (p : ℚ_[2]))) ?_ ?_
  · field_simp; rw [h2eq]; ring
  · field_simp [hp0_2]; rw [h3eq]; push_cast; ring

/-- **Lemma 3.3 (, lines 212–218)**: for a nonzero even integer $n$
with $n^2 + 1 = q$ ($q$ prime), every prime factor $p \mid n$ satisfying $p \equiv 1, 5 \pmod 8$
gives an element $(p, 1) \in S^{(2)}(E_n/\mathbb{Q})$. -/
theorem even_prime_mem_selmerGroup₂ {n q p : ℕ} (hn : n ≠ 0) (heven : Even n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = q)
    (hp : p.Prime) (hpn : p ∣ n) (hp_mod8 : p % 8 = 1 ∨ p % 8 = 5) :
    heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero ∈
      heronianSelmerGroup n hn := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq2, hq5, hqn, hq_divs⟩ := even_sq_add_one_q_props hn heven hq hq_eq
  have hp_mod4 : p % 4 = 1 := by rcases hp_mod8 with h1 | h5 <;> omega
  have hp_sq_q : IsSquare (p : ZMod q) := by
    have hqp_sq : IsSquare (q : ZMod p) := by
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      have hq1 : (q : ZMod p) = 1 := by
        have hcast : ((n ^ 2 + 1 : ℕ) : ZMod p) = (q : ZMod p) := congrArg Nat.cast hq_eq
        push_cast at hcast; rw [hn0] at hcast; linear_combination -hcast
      rw [hq1]; exact ⟨1, by ring⟩
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp_mod4 hq2).mp hqp_sq
  refine mem_selmerGroup₂_of_padic_sols hn hp.pos Nat.one_pos
    (prime_dvd_support_of_dvd_n hpn) fun l hl_prime hl_bad ↦ ?_
  by_cases hl2 : l = 2
  · subst hl2
    rcases hp_mod8 with hp1 | hp5
    · exact (padic_two_sol_symm_of_mod_eight_eq_one n hp1).1
    · exact padic_two_sol_even_of_mod_eight_eq_five heven hp hp5
  · have hl_case : l ∣ n ∨ l = q := by
      rcases hl_bad with h2 | hln | hln21
      · exact absurd h2 hl2
      · exact Or.inl hln
      · exact Or.inr (hq_divs l hl_prime.out hln21)
    rcases hl_case with hln | hlq
    · by_cases hlp : l = p
      · subst hlp; exact padic_odd_sol_of_dvd_of_dvd_n hl2 hp_mod4 dvd_rfl hpn
      · exact padic_odd_sol_of_dvd_n_of_not_dvd hl2 hp.pos hln
          (fun h ↦ hlp ((Nat.prime_dvd_prime_iff_eq hl_prime.out hp).mp h))
    · subst l
      have hp0_mod : (p : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hqp ↦ hqn (hqp.trans hpn)
      exact padic_q_sol_of_isSquare 1 hq2 (by omega) (by simpa using hq_eq) hp.pos hp0_mod hp_sq_q

/-! ### Lemma 3.4: `(1, q)` for odd $n$ with $\Omega_{5, n} = 0$ -/

/-- Local solvability at `l = 2` for `(1, q)` when `n` is odd and `n^2 + 1 = 2 * q`. -/
private lemma padic_two_sol_one_q {n q : ℕ} (hodd : Odd n) (hq_eq : n ^ 2 + 1 = 2 * q) :
    ∃ z₁ z₂ z₃ : ℚ_[2],
      SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(n : ℚ_[2]) ^ 2) (1 : ℕ) q z₁ z₂ z₃ := by
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 5 := by
    obtain ⟨k, rfl⟩ := hodd
    obtain ⟨m, hm⟩ : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    have h1 : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k * (k + 1)) + 1) := by ring
    omega
  rcases hq_mod8 with hq1 | hq5_8
  · exact (padic_two_sol_symm_of_mod_eight_eq_one n hq1).2
  · obtain ⟨w₁, hw₁⟩ := isSquare_padic_two_of_intCast_mod_eight (a := (q : ℤ) + 4) (by omega)
    have h1eq : w₁ ^ 2 = (q : ℚ_[2]) + 4 := by simpa [sq, eq_comm] using hw₁
    have h2q : 2 * (q : ℚ_[2]) = (n : ℚ_[2]) ^ 2 + 1 := by
      have hcast : ((n ^ 2 + 1 : ℕ) : ℚ_[2]) = ((2 * q : ℕ) : ℚ_[2]) := congrArg Nat.cast hq_eq
      push_cast at hcast; exact hcast.symm
    refine exists_heronianHomogSol (w₁ / 2) (1 / 2) (3 / 2) ?_ ?_
    · field_simp; rw [h1eq]; ring
    · field_simp; rw [h1eq]; linear_combination -4 * h2q

/-- Local solvability at an odd prime `l ∣ n` for `(1, q)` (`n` squarefree, `n^2 + 1 = 2 * q`,
`l % 8 ≠ 5`). -/
private lemma padic_odd_sol_one_q_of_dvd_n {n q l : ℕ} (hsf : Squarefree n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q) (hqn : ¬ q ∣ n)
    [hl_prime : Fact l.Prime] (hl2 : l ≠ 2) (hln : l ∣ n) (hl_ne5 : l % 8 ≠ 5) :
    ∃ z₁ z₂ z₃ : ℚ_[l],
      SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) (1 : ℕ) q z₁ z₂ z₃ := by
  have hl_odd : l % 2 = 1 := Nat.odd_iff.mp (hl_prime.out.odd_of_ne_two hl2)
  have : 2 ≤ l := hl_prime.out.two_le
  have hl_cases : (l % 8 = 1 ∨ l % 8 = 7) ∨ l % 8 = 3 := by omega
  rcases hl_cases with hl17 | hl3
  · obtain ⟨w₃, hw₃⟩ := isSquare_padic_of_odd_prime_intCast (p := l) (a := 2) hl2
      (by exact_mod_cast zmod_two_ne_zero hl2)
      (by rw [Int.cast_ofNat]; exact (ZMod.exists_sq_eq_two_iff hl2).mpr hl17)
    have h3eq : w₃ ^ 2 = (2 : ℚ_[l]) := by simpa [sq, eq_comm] using hw₃
    have h2q : 2 * (q : ℚ_[l]) = (n : ℚ_[l]) ^ 2 + 1 := by
      have hcast : ((n ^ 2 + 1 : ℕ) : ℚ_[l]) = ((2 * q : ℕ) : ℚ_[l]) := congrArg Nat.cast hq_eq
      push_cast at hcast; exact hcast.symm
    refine exists_heronianHomogSol 1 0 w₃ (by simp) ?_
    push_cast; rw [h3eq]; linear_combination -h2q
  · obtain ⟨α, hα⟩ := (isSquare_q_zmod_iff hl2 hq_eq hln).2.mpr (Or.inr hl3)
    obtain ⟨m, rfl⟩ := hln
    have hm0_mod : (m : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun ⟨r, hr⟩ ↦ hl_prime.out.not_isUnit (hsf l ⟨r, by rw [hr]; ring⟩)
    have hq0_l : (q : ZMod l) ≠ 0 := fun h0 ↦
      hqn (((Nat.prime_dvd_prime_iff_eq hl_prime.out hq).mp
        ((ZMod.natCast_eq_zero_iff q l).mp h0)) ▸ dvd_mul_right l m)
    obtain ⟨x₃, x₁, hxy⟩ := zmod_exists_sq_sub_sq_eq hl2 hq0_l ((m : ZMod l) ^ 2)
    have hx₃0 : x₃ ≠ 0 := by
      intro hx0
      simp only [hx0, sq, mul_zero, zero_sub] at hxy
      exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨x₁ * (m : ZMod l)⁻¹, by
        calc (-1 : ZMod l) = -((m : ZMod l) * (m : ZMod l)) * ((m : ZMod l)⁻¹) ^ 2 := by
              rw [sq]; field_simp [hm0_mod]
          _ = (x₁ * x₁) * ((m : ZMod l)⁻¹) ^ 2 := by rw [← hxy, neg_neg]
          _ = (x₁ * (m : ZMod l)⁻¹) * (x₁ * (m : ZMod l)⁻¹) := by ring⟩
    let w3_int : ℤ := (q : ℤ) * ((x₁.val : ℤ) ^ 2 + (m : ℤ) ^ 2)
    have hw3_mod : (w3_int : ZMod l) = ((q : ZMod l) * x₃) ^ 2 := by
      simp only [w3_int, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_pow,
        ZMod.natCast_zmod_val]
      have hxm : x₁ ^ 2 + (m : ZMod l) ^ 2 = (q : ZMod l) * x₃ ^ 2 := by linear_combination -hxy
      rw [hxm]; ring
    obtain ⟨w₃, hw₃⟩ := isSquare_padic_of_odd_prime_intCast hl2
      (by rw [hw3_mod]; exact pow_ne_zero 2 (mul_ne_zero hq0_l hx₃0))
      ⟨(q : ZMod l) * x₃, by simpa [sq] using hw3_mod⟩
    let w2_int : ℤ := (q : ℤ) * ((l : ℤ) ^ 2 * (x₁.val : ℤ) ^ 2 - 1)
    have hw2_mod : (w2_int : ZMod l) = α ^ 2 := by
      simp only [w2_int, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow,
        ZMod.natCast_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_sub, Int.cast_one]
      rw [mul_neg_one, sq, hα]
    have hw2_0 : (w2_int : ZMod l) ≠ 0 := by
      rw [hw2_mod]; intro h0
      rw [sq_eq_zero_iff] at h0; rw [h0, mul_zero, neg_eq_zero] at hα; exact hq0_l hα
    obtain ⟨w₂, hw₂⟩ :=
      isSquare_padic_of_odd_prime_intCast hl2 hw2_0 ⟨α, by simpa [sq] using hw2_mod⟩
    have hq0_padic : (q : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have h2eq : w₂ ^ 2 = (q : ℚ_[l]) * ((l : ℚ_[l]) ^ 2 * (x₁.val : ℚ_[l]) ^ 2 - 1) := by
      simpa [w2_int, sq, eq_comm] using hw₂
    have h3eq : w₃ ^ 2 = (q : ℚ_[l]) * ((x₁.val : ℚ_[l]) ^ 2 + (m : ℚ_[l]) ^ 2) := by
      simpa [w3_int, sq, eq_comm] using hw₃
    refine exists_heronianHomogSol ((l : ℚ_[l]) * (x₁.val : ℚ_[l])) (w₂ / (q : ℚ_[l]))
      ((l : ℚ_[l]) * (w₃ / (q : ℚ_[l]))) ?_ ?_
    · push_cast; field_simp [hq0_padic]; rw [h2eq]; ring
    · push_cast; field_simp [hq0_padic]; rw [h3eq]; ring

/-- Local solvability at `l = q` for `(1, q)` when `n` is odd and `n^2 + 1 = 2 * q`. -/
private lemma padic_q_sol_one_q {n q : ℕ} [Fact q.Prime] (hq_mod4 : q % 4 = 1) (hq2 : q ≠ 2)
    (hq_eq : n ^ 2 + 1 = 2 * q) :
    ∃ z₁ z₂ z₃ : ℚ_[q],
      SplitCubicHomogSol (0 : ℚ_[q]) 1 (-(n : ℚ_[q]) ^ 2) (1 : ℕ) q z₁ z₂ z₃ := by
  have h1q_mod : ((1 - (q : ℤ) : ℤ) : ZMod q) = 1 := by simp
  obtain ⟨w₁, hw₁⟩ := isSquare_padic_of_odd_prime_intCast (p := q) hq2
    (by rw [h1q_mod]; exact one_ne_zero) (by rw [h1q_mod]; exact ⟨1, by ring⟩)
  obtain ⟨w₂, hw₂⟩ := isSquare_padic_of_odd_prime_intCast (p := q) (a := -1) hq2
    (by simp) (by simp [ZMod.exists_sq_eq_neg_one_iff, hq_mod4])
  have h1eq : w₁ ^ 2 = 1 - (q : ℚ_[q]) := by simpa [sq, eq_comm] using hw₁
  have h2eq : w₂ ^ 2 = (-1 : ℚ_[q]) := by simpa [sq, eq_comm] using hw₂
  have h2q : 2 * (q : ℚ_[q]) = (n : ℚ_[q]) ^ 2 + 1 := by
    have hcast : ((n ^ 2 + 1 : ℕ) : ℚ_[q]) = ((2 * q : ℕ) : ℚ_[q]) := congrArg Nat.cast hq_eq
    push_cast at hcast; exact hcast.symm
  refine exists_heronianHomogSol w₁ w₂ 1 ?_ ?_
  · push_cast; rw [h1eq, h2eq]; ring
  · push_cast; rw [h1eq]; linear_combination -h2q

/-- **Lemma 3.4 (, lines 219–227)**: for a squarefree odd integer $n$ with
$n^2 + 1 = 2q$ ($q$ prime), if $n$ has no prime factor congruent to $5 \pmod 8$, then
$(1, q) \in S^{(2)}(E_n/\mathbb{Q})$. -/
theorem one_q_mem_selmerGroup₂ {n q : ℕ} (hn : n ≠ 0) (hsf : Squarefree n) (hodd : Odd n)
    (hq : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q)
    (hno5 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 ≠ 5) :
    heronianPair n hn one_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) ∈
      heronianSelmerGroup n hn := by
  obtain ⟨hq_mod4, hq2, _, hqn, hq_divs⟩ := odd_sq_add_one_two_mul_q_props hodd hq hq_eq
  have hsupp : ∀ l : ℕ, l.Prime → (l ∣ 1 ∨ l ∣ q) → l = 2 ∨ l ∣ n ∨ l ∣ n ^ 2 + 1 := by
    intro l hl hld
    rcases hld with hl1 | hlq
    · exact absurd hl1 hl.not_dvd_one
    · rw [hq_eq]; exact Or.inr (Or.inr (dvd_mul_of_dvd_right hlq 2))
  refine mem_selmerGroup₂_of_padic_sols hn Nat.one_pos hq.pos hsupp fun l hl_prime hl_bad ↦ ?_
  by_cases hl2 : l = 2
  · subst hl2; exact padic_two_sol_one_q hodd hq_eq
  · have hl_case : l ∣ n ∨ l = q := by
      rcases hl_bad with h2 | hln | hln21
      · exact absurd h2 hl2
      · exact Or.inl hln
      · exact Or.inr ((hq_divs l hl_prime.out hln21).resolve_left hl2)
    rcases hl_case with hln | hlq
    · exact padic_odd_sol_one_q_of_dvd_n hsf hq hq_eq hqn hl2 hln (hno5 l hl_prime.out hln)
    · subst l; exact padic_q_sol_one_q hq_mod4 hq2 hq_eq

end Papers.arxiv_2301_08099

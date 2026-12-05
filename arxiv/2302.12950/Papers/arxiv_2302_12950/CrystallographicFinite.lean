module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12950.BasicProperties

/-!
# Crystallographic Finiteness of Two-Disk Systems for $\lcm(n_1, n_2) \in \{2, 3, 4, 6\}$

Formalizes the necessity direction of Theorem 1: whenever
$n_1, n_2 \ge 1$ satisfy $\lcm(n_1, n_2) \in \{1, 2, 3, 4, 6\}$, the two-disk compound symmetry
group $GG_{n_1, n_2}(r, r)$ is finite for every radius $r \in \mathbb{R}$:

* **Discrete cyclotomic lattice**: for $L \in \{1, 2, 3, 4, 6\}$, all $L$-th roots of unity lie in
  the discrete rank-2 lattice $\mathbb{Z} \oplus \mathbb{Z}\omega \subset \mathbb{C}$ (with
  $\omega = i$ when $L \mid 4$ and $\omega = e^{i\pi/3}$ when $L \mid 6$).
* **Finite disk-cell partition**: every generator word in `twoDiskGroupComplex n₁ n₂ r r` acts as
  an affine map $z \mapsto \zeta_L^k z + t$ ($k \in \text{Fin } L$, $t \in \mathbb{Z}[\omega]$ with
  $\|t\| \le 2(1 + |r|)$) on each cell of the finite partition of
  `Metric.closedBall (-1) r ∪ Metric.closedBall 1 r` determined by the finitely many preimage disks,
  embedding `twoDiskGroupComplex n₁ n₂ r r` injectively into a finite function type.

## Main declarations

* `Papers.arxiv_2302_12950.finite_twoDiskGroup_of_lcm_mem`.

## Source correspondence

* Subsection "Infinite Groups" (, necessity direction):
  `finite_twoDiskGroup_of_lcm_mem`.

## Formalization Notes

None.
-/

public section

open scoped Real

namespace Papers.arxiv_2302_12950

section CrystallographicFinite

private noncomputable def latticeOmega (L : ℕ) : ℂ :=
  if L = 3 ∨ L = 6 then Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) else Complex.I

private lemma latticeOmega_sq (L : ℕ) :
    latticeOmega L ^ 2 = if L = 3 ∨ L = 6 then latticeOmega L - 1 else -1 := by
  dsimp [latticeOmega]
  split_ifs with h36
  · rw [← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * ((Real.pi / 3 : ℝ) * Complex.I) =
        ↑(((2 : ℕ) : ℝ) * (Real.pi / 3)) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hcos : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 3)) = -1 / 2 := by
      rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hsin : Real.sin (((2 : ℕ) : ℝ) * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin]
    push_cast
    ring
  · exact Complex.I_sq

private noncomputable def latticePt (L : ℕ) (a b : ℤ) : ℂ :=
  (a : ℂ) + (b : ℂ) * latticeOmega L

private lemma latticePt_zero (L : ℕ) : latticePt L 0 0 = 0 := by
  simp [latticePt]

private lemma latticePt_one (L : ℕ) : latticePt L 1 0 = 1 := by
  simp [latticePt]

private lemma latticePt_add (L : ℕ) (a₁ b₁ a₂ b₂ : ℤ) :
    latticePt L a₁ b₁ + latticePt L a₂ b₂ = latticePt L (a₁ + a₂) (b₁ + b₂) := by
  simp only [latticePt]
  push_cast
  ring

private lemma latticePt_sub (L : ℕ) (a₁ b₁ a₂ b₂ : ℤ) :
    latticePt L a₁ b₁ - latticePt L a₂ b₂ = latticePt L (a₁ - a₂) (b₁ - b₂) := by
  simp only [latticePt]
  push_cast
  ring

private lemma latticePt_mul_omega (L : ℕ) (a b : ℤ) :
    ∃ a' b' : ℤ, latticePt L a b * latticeOmega L = latticePt L a' b' := by
  have hsq := latticeOmega_sq L
  split_ifs at hsq with h36
  · refine ⟨-b, a + b, ?_⟩
    simp only [latticePt]
    calc ((a : ℂ) + (b : ℂ) * latticeOmega L) * latticeOmega L
        = (a : ℂ) * latticeOmega L + (b : ℂ) * latticeOmega L ^ 2 := by ring
      _ = (a : ℂ) * latticeOmega L + (b : ℂ) * (latticeOmega L - 1) := by rw [hsq]
      _ = ((-b : ℤ) : ℂ) + ((a + b : ℤ) : ℂ) * latticeOmega L := by push_cast; ring
  · refine ⟨-b, a, ?_⟩
    simp only [latticePt]
    calc ((a : ℂ) + (b : ℂ) * latticeOmega L) * latticeOmega L
        = (a : ℂ) * latticeOmega L + (b : ℂ) * latticeOmega L ^ 2 := by ring
      _ = (a : ℂ) * latticeOmega L + (b : ℂ) * (-1) := by rw [hsq]
      _ = ((-b : ℤ) : ℂ) + (a : ℂ) * latticeOmega L := by push_cast; ring

private lemma latticePt_mul (L : ℕ) (a₁ b₁ a₂ b₂ : ℤ) :
    ∃ a' b' : ℤ, latticePt L a₁ b₁ * latticePt L a₂ b₂ = latticePt L a' b' := by
  obtain ⟨c, d, hcd⟩ := latticePt_mul_omega L a₁ b₁
  refine ⟨a₁ * a₂ + c * b₂, b₁ * a₂ + d * b₂, ?_⟩
  have hmul : latticePt L a₁ b₁ * latticePt L a₂ b₂ =
      latticePt L a₁ b₁ * (a₂ : ℂ) + (latticePt L a₁ b₁ * latticeOmega L) * (b₂ : ℂ) := by
    dsimp [latticePt]
    ring
  rw [hmul, hcd]
  simp only [latticePt]
  push_cast
  ring

private noncomputable def crystRoot (L : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / L : ℝ) * Complex.I)

private lemma crystRoot_is_latticePt {L : ℕ} (hL : L ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    ∃ a b : ℤ, crystRoot L = latticePt L a b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, 0, ?_⟩
    rw [crystRoot, show (2 * Real.pi / (1 : ℕ) : ℝ) * Complex.I = 2 * ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I, latticePt_one]
  · refine ⟨-1, 0, ?_⟩
    rw [crystRoot, show (2 * Real.pi / (2 : ℕ) : ℝ) * Complex.I = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
    simp [latticePt]
  · refine ⟨-1, 1, ?_⟩
    have hsq := latticeOmega_sq 3
    simp only [true_or, ↓reduceIte] at hsq
    have h3 : crystRoot 3 = latticeOmega 3 - 1 := by
      rw [crystRoot, ← hsq]
      dsimp [latticeOmega]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h3]
    simp only [latticePt]
    push_cast
    ring
  · refine ⟨0, 1, ?_⟩
    dsimp [crystRoot, latticeOmega, latticePt]
    rw [show (2 * Real.pi / 4 : ℝ) * Complex.I =
      ↑Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    push_cast
    ring
  · refine ⟨0, 1, ?_⟩
    dsimp [crystRoot, latticeOmega, latticePt]
    push_cast
    ring

private lemma crystRoot_npow_is_latticePt {L : ℕ} (hL : L ∈ ({1, 2, 3, 4, 6} : Set ℕ)) (m : ℕ) :
    ∃ a b : ℤ, crystRoot L ^ m = latticePt L a b := by
  induction m with
  | zero => exact ⟨1, 0, by rw [pow_zero, latticePt_one]⟩
  | succ m ih =>
    rcases ih with ⟨a₁, b₁, h₁⟩
    obtain ⟨a₂, b₂, h₂⟩ := crystRoot_is_latticePt hL
    rw [pow_succ, h₁, h₂]
    exact latticePt_mul L a₁ b₁ a₂ b₂

private lemma crystRoot_pow_self {L : ℕ} (hL : L ≠ 0) : crystRoot L ^ L = 1 := by
  rw [crystRoot, ← Complex.exp_nat_mul]
  have h : ((L : ℕ) : ℂ) * ((2 * Real.pi / L : ℝ) * Complex.I) = 2 * ↑Real.pi * Complex.I := by
    have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    push_cast
    field_simp [hLr]
  rw [h, Complex.exp_two_pi_mul_I]

private lemma divisor_rot_crystRoot {n L : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ L)
    (hL : L ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    ∃ k : Fin L, Complex.exp ((-2 * Real.pi / n : ℝ) * Complex.I) = crystRoot L ^ (k : ℕ) ∧
      ∃ a b : ℤ, Complex.exp ((-2 * Real.pi / n : ℝ) * Complex.I) = latticePt L a b := by
  have hL_pos : 0 < L := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hdvd with ⟨q, rfl⟩
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hL_pos
    · exact hq
  let m : ℕ := (n - 1) * q
  have hm_lt : m < n * q :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by omega) zero_lt_one) hq_pos
  have heq : Complex.exp ((-2 * Real.pi / n : ℝ) * Complex.I) = crystRoot (n * q) ^ m := by
    rw [crystRoot, ← Complex.exp_nat_mul]
    have hdiff : ((m : ℕ) : ℂ) * ((2 * Real.pi / (n * q : ℕ) : ℝ) * Complex.I) -
        ((-2 * Real.pi / n : ℝ) * Complex.I) = 2 * ↑Real.pi * Complex.I := by
      have hnr : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqr : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hm_eq : (m : ℝ) = ((n : ℝ) - 1) * q := by
        dsimp [m]
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      have hm_eq_c : ((m : ℕ) : ℂ) = ((n : ℂ) - 1) * (q : ℂ) := by exact_mod_cast hm_eq
      push_cast
      rw [hm_eq_c]
      calc (((n : ℂ) - 1) * (q : ℂ)) * (2 * ↑Real.pi / ((n : ℂ) * (q : ℂ)) * Complex.I) -
            (-2 * ↑Real.pi / (n : ℂ) * Complex.I)
          = 2 * ↑Real.pi * Complex.I *
              ((((n : ℂ) - 1) * (q : ℂ)) / ((n : ℂ) * (q : ℂ)) + 1 / (n : ℂ)) := by ring
        _ = 2 * ↑Real.pi * Complex.I * 1 := by
            congr 1
            field_simp [hnr, hqr]
            ring
        _ = 2 * ↑Real.pi * Complex.I := mul_one _
    have hadd : ((m : ℕ) : ℂ) * ((2 * Real.pi / (n * q : ℕ) : ℝ) * Complex.I) =
        2 * ↑Real.pi * Complex.I + ((-2 * Real.pi / n : ℝ) * Complex.I) :=
      eq_add_of_sub_eq hdiff
    rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  refine ⟨⟨m, hm_lt⟩, heq, ?_⟩
  rw [heq]
  exact crystRoot_npow_is_latticePt hL m

private lemma finite_lattice_ball (L : ℕ) (B : ℝ) :
    {p : ℤ × ℤ | ‖latticePt L p.1 p.2‖ ≤ B}.Finite := by
  by_cases hB : B < 0
  · suffices h : {p : ℤ × ℤ | ‖latticePt L p.1 p.2‖ ≤ B} = ∅ by
      rw [h]; exact Set.finite_empty
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hB (norm_nonneg _)
  · push Not at hB
    let N : ℤ := Int.ceil (2 * B) + 2
    have hsub : {p : ℤ × ℤ | ‖latticePt L p.1 p.2‖ ≤ B} ⊆
        (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) := by
      intro p hp
      simp only [Set.mem_ofPred_eq, latticePt] at hp
      have hre : |((p.1 : ℂ) + (p.2 : ℂ) * latticeOmega L).re| ≤ B :=
        (Complex.abs_re_le_norm _).trans hp
      have him : |((p.1 : ℂ) + (p.2 : ℂ) * latticeOmega L).im| ≤ B :=
        (Complex.abs_im_le_norm _).trans hp
      dsimp [latticeOmega] at hre him
      split_ifs at hre him with h36
      · rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three] at hre him
        simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.intCast_im, Complex.ofReal_im, Complex.I_im,
          mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_mul,
          zero_add] at hre him
        have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have hb_abs : |(p.2 : ℝ)| ≤ 2 * B := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)] at him
          nlinarith [abs_nonneg (p.2 : ℝ)]
        have ha_abs : |(p.1 : ℝ)| ≤ 2 * B := by
          rw [abs_le] at hre hb_abs ⊢
          constructor <;> linarith
        have hceil : 2 * B ≤ (N : ℝ) := by
          dsimp [N]
          push_cast
          linarith [Int.le_ceil (2 * B)]
        have ha_int : -N ≤ p.1 ∧ p.1 ≤ N := by
          rw [abs_le] at ha_abs
          exact ⟨by exact_mod_cast (by linarith : (-N : ℝ) ≤ p.1),
            by exact_mod_cast (by linarith : (p.1 : ℝ) ≤ N)⟩
        have hb_int : -N ≤ p.2 ∧ p.2 ≤ N := by
          rw [abs_le] at hb_abs
          exact ⟨by exact_mod_cast (by linarith : (-N : ℝ) ≤ p.2),
            by exact_mod_cast (by linarith : (p.2 : ℝ) ≤ N)⟩
        exact ⟨ha_int, hb_int⟩
      · simp only [Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.mul_im, zero_add] at hre him
        have hceil : B ≤ (N : ℝ) := by
          dsimp [N]
          push_cast
          linarith [Int.le_ceil (2 * B)]
        have ha_int : -N ≤ p.1 ∧ p.1 ≤ N := by
          rw [abs_le] at hre
          exact ⟨by exact_mod_cast (by linarith : (-N : ℝ) ≤ p.1),
            by exact_mod_cast (by linarith : (p.1 : ℝ) ≤ N)⟩
        have hb_int : -N ≤ p.2 ∧ p.2 ≤ N := by
          rw [abs_le] at him
          exact ⟨by exact_mod_cast (by linarith : (-N : ℝ) ≤ p.2),
            by exact_mod_cast (by linarith : (p.2 : ℝ) ≤ N)⟩
        exact ⟨ha_int, hb_int⟩
    exact ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset hsub

/-- Necessity direction of Theorem 1: whenever
`1 ≤ n₁`, `1 ≤ n₂`, and `Nat.lcm n₁ n₂ ∈ ({1, 2, 3, 4, 6} : Set ℕ)`, the equal-radius two-disk
group `twoDiskGroup n₁ n₂ r r` is finite for every radius `r : ℝ`. -/
theorem finite_twoDiskGroup_of_lcm_mem {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlcm : Nat.lcm n₁ n₂ ∈ ({1, 2, 3, 4, 6} : Set ℕ)) (r : ℝ) :
    Finite (twoDiskGroup n₁ n₂ r r) := by
  rw [finite_twoDiskGroup_iff_complex]
  by_cases hr : r ≤ 0
  · have hbot : twoDiskGroupComplex n₁ n₂ r r = ⊥ := by
      rw [← map_twoDiskGroup_planarComplexPermOpEquiv, twoDiskGroup_eq_bot_of_nonpos hr hr,
        Subgroup.map_bot]
    rw [hbot]
    infer_instance
  push Not at hr
  let L : ℕ := Nat.lcm n₁ n₂
  have hL_pos : 0 < L := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlcm
    rcases hlcm with h | h | h | h | h <;> omega
  have : NeZero L := ⟨hL_pos.ne'⟩
  obtain ⟨k₁, hk₁_eq, a₁, b₁, hk₁_lat⟩ := divisor_rot_crystRoot hn₁ (Nat.dvd_lcm_left n₁ n₂) hlcm
  obtain ⟨k₂, hk₂_eq, a₂, b₂, hk₂_lat⟩ := divisor_rot_crystRoot hn₂ (Nat.dvd_lcm_right n₁ n₂) hlcm
  let D : Set ℂ := Metric.closedBall (-1 : ℂ) r ∪ Metric.closedBall (1 : ℂ) r
  have hD_inv : ∀ g ∈ twoDiskGroupComplex n₁ n₂ r r,
      (∀ z ∈ D, leftOpApply g z ∈ D) ∧ (∀ z ∉ D, leftOpApply g z = z) := by
    intro g hg
    rw [twoDiskGroupComplex_def] at hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro y (rfl | rfl)
      · constructor
        · intro z hz
          by_cases hzm : z ∈ Metric.closedBall (-1 : ℂ) r
          · left
            rw [leftOpApply_complexLeftGen_of_mem hzm, Metric.mem_closedBall, dist_eq_norm,
              sub_neg_eq_add]
            have hcancel :
                -1 + Complex.exp ((-2 * Real.pi / n₁ : ℝ) * Complex.I) * (z - -1) + 1 =
                  Complex.exp ((-2 * Real.pi / n₁ : ℝ) * Complex.I) * (z - -1) := by ring
            rw [hcancel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            simpa [Metric.mem_closedBall, dist_eq_norm] using hzm
          · rwa [leftOpApply_complexLeftGen_of_notMem hzm]
        · intro z hz
          simp only [D, Set.mem_union, not_or] at hz
          exact leftOpApply_complexLeftGen_of_notMem hz.1
      · constructor
        · intro z hz
          by_cases hzm : z ∈ Metric.closedBall (1 : ℂ) r
          · right
            rw [leftOpApply_complexRightGen_of_mem hzm, Metric.mem_closedBall, dist_eq_norm,
              add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            simpa [Metric.mem_closedBall, dist_eq_norm] using hzm
          · rwa [leftOpApply_complexRightGen_of_notMem hzm]
        · intro z hz
          simp only [D, Set.mem_union, not_or] at hz
          exact leftOpApply_complexRightGen_of_notMem hz.2
    · exact ⟨fun _ hz ↦ by rwa [leftOpApply_one], fun _ _ ↦ leftOpApply_one _⟩
    · intro u v _ _ ihu ihv
      exact ⟨fun z hz ↦ by rw [leftOpApply_mul]; exact ihv.1 _ (ihu.1 z hz),
        fun z hz ↦ by rw [leftOpApply_mul, ihu.2 z hz, ihv.2 z hz]⟩
    · intro u _ ihu
      constructor
      · intro z hz
        by_contra hnot
        have hfix := ihu.2 _ hnot
        rw [leftOpApply_apply_inv] at hfix
        exact hnot (hfix ▸ hz)
      · intro z hz
        have h := congrArg (leftOpApply u⁻¹) (ihu.2 z hz)
        simpa using h.symm
  have hD_bound : ∀ z ∈ D, ‖z‖ ≤ 1 + r := by
    intro z hz
    rcases hz with hz | hz
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
      calc ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
        _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ r + 1 := by norm_num; linarith
        _ = 1 + r := by ring
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by norm_num; linarith
        _ = 1 + r := by ring
  let B : ℝ := 2 * (1 + r)
  let F : Set (Fin L × ℤ × ℤ) :=
    Set.univ ×ˢ {p : ℤ × ℤ | ‖latticePt L p.1 p.2‖ ≤ B}
  have hF_fin : F.Finite := Set.finite_univ.prod (finite_lattice_ball L B)
  have : Fintype F := hF_fin.fintype
  classical
  let sig : D → Finset F × Finset F := fun z ↦
    (Finset.univ.filter fun f : F ↦
        crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2 ∈
          Metric.closedBall (-1 : ℂ) r,
     Finset.univ.filter fun f : F ↦
        crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2 ∈ Metric.closedBall (1 : ℂ) r)
  let Cell := Set.range sig
  have : Finite Cell := Finite.of_injective Subtype.val Subtype.val_injective
  have hgen_cell : ∀ (y : (Equiv.Perm ℂ)ᵐᵒᵖ),
      y ∈ ({complexLeftGen r n₁, complexRightGen r n₂} : Set ((Equiv.Perm ℂ)ᵐᵒᵖ)) →
      ∀ (c : Cell) (k : Fin L) (a b : ℤ),
        ∃ (k' : Fin L) (a' b' : ℤ),
          ∀ z : D, sig z = c.1 →
            leftOpApply y (crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b) =
              crystRoot L ^ (k' : ℕ) * z.1 + latticePt L a' b' := by
    rintro y (rfl | rfl) c k a b
    · by_cases hmem_cell : ∃ f : F, f.1 = (k, a, b) ∧ f ∈ c.1.1
      · rcases hmem_cell with ⟨f, hfeq, hfc⟩
        obtain ⟨u, v, huv⟩ := latticePt_mul L a₁ b₁ a b
        refine ⟨k₁ + k, a₁ + u - 1, b₁ + v, fun z hz ↦ ?_⟩
        have hfz : f ∈ (sig z).1 := hz ▸ hfc
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and, hfeq] at hfz
        rw [leftOpApply_complexLeftGen_of_mem hfz, hk₁_eq]
        have hpow : crystRoot L ^ (k₁ : ℕ) * crystRoot L ^ (k : ℕ) =
            crystRoot L ^ ((k₁ + k : Fin L) : ℕ) := by
          rw [← pow_add, Fin.val_add]
          conv_lhs => arg 2; rw [← Nat.mod_add_div ((k₁ : ℕ) + (k : ℕ)) L]
          rw [pow_add, pow_mul, crystRoot_pow_self hL_pos.ne', one_pow, mul_one]
        have hlat_eq : crystRoot (Nat.lcm n₁ n₂) ^ (k₁ : ℕ) * (latticePt L a b + 1) - 1 =
            latticePt L (a₁ + u - 1) (b₁ + v) := by
          rw [← hk₁_eq, hk₁_lat, mul_add, mul_one, huv]
          rw [latticePt_add, ← latticePt_one L, latticePt_sub]
          congr 1 <;> ring
        rw [sub_neg_eq_add]
        calc -1 + crystRoot (Nat.lcm n₁ n₂) ^ (k₁ : ℕ) *
              (crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1)
            = (crystRoot L ^ (k₁ : ℕ) * crystRoot L ^ (k : ℕ)) * z.1 +
                (crystRoot (Nat.lcm n₁ n₂) ^ (k₁ : ℕ) * (latticePt L a b + 1) - 1) := by ring
          _ = crystRoot L ^ ((k₁ + k : Fin L) : ℕ) * z.1 +
                latticePt L (a₁ + u - 1) (b₁ + v) := by rw [hpow, hlat_eq]
      · refine ⟨k, a, b, fun z hz ↦ ?_⟩
        apply leftOpApply_complexLeftGen_of_notMem
        intro hzm
        by_cases hfF : (k, a, b) ∈ F
        · apply hmem_cell
          refine ⟨⟨(k, a, b), hfF⟩, rfl, ?_⟩
          rw [← hz]
          simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hzm
        · apply hfF
          simp only [F, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
          have hnorm_rot : ‖crystRoot L ^ (k : ℕ) * z.1‖ = ‖z.1‖ := by
            rw [norm_mul, norm_pow, crystRoot, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
          have hzm' : ‖crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hzm
          have hzB := hD_bound z.1 z.2
          calc ‖latticePt L a b‖
              = ‖(crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1) -
                  crystRoot L ^ (k : ℕ) * z.1 - 1‖ := by ring_nf
            _ ≤ ‖crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1‖ +
                  ‖crystRoot L ^ (k : ℕ) * z.1‖ + ‖(1 : ℂ)‖ := by
                have h1 := norm_sub_le
                  ((crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1) -
                    crystRoot L ^ (k : ℕ) * z.1) 1
                have h2 := norm_sub_le (crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b + 1)
                  (crystRoot L ^ (k : ℕ) * z.1)
                linarith
            _ ≤ r + (1 + r) + 1 := by rw [hnorm_rot]; norm_num; linarith
            _ = B := by dsimp [B]; ring
    · by_cases hmem_cell : ∃ f : F, f.1 = (k, a, b) ∧ f ∈ c.1.2
      · rcases hmem_cell with ⟨f, hfeq, hfc⟩
        obtain ⟨u, v, huv⟩ := latticePt_mul L a₂ b₂ a b
        refine ⟨k₂ + k, 1 + u - a₂, v - b₂, fun z hz ↦ ?_⟩
        have hfz : f ∈ (sig z).2 := hz ▸ hfc
        simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and, hfeq] at hfz
        rw [leftOpApply_complexRightGen_of_mem hfz, hk₂_eq]
        have hpow : crystRoot L ^ (k₂ : ℕ) * crystRoot L ^ (k : ℕ) =
            crystRoot L ^ ((k₂ + k : Fin L) : ℕ) := by
          rw [← pow_add, Fin.val_add]
          conv_lhs => arg 2; rw [← Nat.mod_add_div ((k₂ : ℕ) + (k : ℕ)) L]
          rw [pow_add, pow_mul, crystRoot_pow_self hL_pos.ne', one_pow, mul_one]
        have hlat_eq : 1 + crystRoot (Nat.lcm n₁ n₂) ^ (k₂ : ℕ) * (latticePt L a b - 1) =
            latticePt L (1 + u - a₂) (v - b₂) := by
          rw [← hk₂_eq, hk₂_lat, mul_sub, mul_one, huv, ← latticePt_one L, latticePt_sub,
            latticePt_add]
          congr 1 <;> ring
        calc 1 + crystRoot (Nat.lcm n₁ n₂) ^ (k₂ : ℕ) *
              (crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1)
            = (crystRoot L ^ (k₂ : ℕ) * crystRoot L ^ (k : ℕ)) * z.1 +
                (1 + crystRoot (Nat.lcm n₁ n₂) ^ (k₂ : ℕ) * (latticePt L a b - 1)) := by ring
          _ = crystRoot L ^ ((k₂ + k : Fin L) : ℕ) * z.1 +
                latticePt L (1 + u - a₂) (v - b₂) := by rw [hpow, hlat_eq]
      · refine ⟨k, a, b, fun z hz ↦ ?_⟩
        apply leftOpApply_complexRightGen_of_notMem
        intro hzm
        by_cases hfF : (k, a, b) ∈ F
        · apply hmem_cell
          refine ⟨⟨(k, a, b), hfF⟩, rfl, ?_⟩
          rw [← hz]
          simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hzm
        · apply hfF
          simp only [F, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
          have hnorm_rot : ‖crystRoot L ^ (k : ℕ) * z.1‖ = ‖z.1‖ := by
            rw [norm_mul, norm_pow, crystRoot, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
          have hzm' : ‖crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hzm
          have hzB := hD_bound z.1 z.2
          calc ‖latticePt L a b‖
              = ‖(crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1) -
                  crystRoot L ^ (k : ℕ) * z.1 + 1‖ := by ring_nf
            _ ≤ ‖crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1‖ +
                  ‖crystRoot L ^ (k : ℕ) * z.1‖ + ‖(1 : ℂ)‖ := by
                have h1 := norm_add_le
                  ((crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1) -
                    crystRoot L ^ (k : ℕ) * z.1) 1
                have h2 := norm_sub_le (crystRoot L ^ (k : ℕ) * z.1 + latticePt L a b - 1)
                  (crystRoot L ^ (k : ℕ) * z.1)
                linarith
            _ ≤ r + (1 + r) + 1 := by rw [hnorm_rot]; norm_num; linarith
            _ = B := by dsimp [B]; ring
  have hgen_mem : ∀ y ∈ ({complexLeftGen r n₁, complexRightGen r n₂} : Set ((Equiv.Perm ℂ)ᵐᵒᵖ)),
      y ∈ twoDiskGroupComplex n₁ n₂ r r := by
    rintro y (rfl | rfl)
    · exact complexLeftGen_mem n₁ n₂ r r
    · exact complexRightGen_mem n₁ n₂ r r
  have hpos_word : ∀ g ∈ twoDiskGroupComplex n₁ n₂ r r, ∀ c : Cell,
      ∃ f : F, ∀ z : D, sig z = c.1 →
        leftOpApply g z.1 = crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2 := by
    have hstep_gen : ∀ (u : (Equiv.Perm ℂ)ᵐᵒᵖ) (y : (Equiv.Perm ℂ)ᵐᵒᵖ),
        u ∈ twoDiskGroupComplex n₁ n₂ r r →
        y ∈ ({complexLeftGen r n₁, complexRightGen r n₂} : Set ((Equiv.Perm ℂ)ᵐᵒᵖ)) →
        (∀ c : Cell, ∃ f : F, ∀ z : D, sig z = c.1 →
          leftOpApply u z.1 = crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2) →
        ∀ c : Cell, ∃ f' : F, ∀ z : D, sig z = c.1 →
          leftOpApply (u * y) z.1 =
            crystRoot L ^ (f'.1.1 : ℕ) * z.1 + latticePt L f'.1.2.1 f'.1.2.2 := by
      intro u y hu hy ihu c
      obtain ⟨f, hf⟩ := ihu c
      obtain ⟨k', a', b', heq⟩ := hgen_cell y hy c f.1.1 f.1.2.1 f.1.2.2
      have h0 : ∀ z : D, sig z = c.1 →
          leftOpApply (u * y) z.1 = crystRoot L ^ (k' : ℕ) * z.1 + latticePt L a' b' := by
        intro z hz
        rw [leftOpApply_mul, hf z hz]
        exact heq z hz
      rcases c.2 with ⟨z₀, hz₀⟩
      have hfF : (k', a', b') ∈ F := by
        simp only [F, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
        have hmemD : leftOpApply (u * y) z₀.1 ∈ D :=
          (hD_inv (u * y) (Subgroup.mul_mem _ hu (hgen_mem y hy))).1 z₀.1 z₀.2
        have hyz := h0 z₀ hz₀
        have hnorm_rot : ‖crystRoot L ^ (k' : ℕ) * z₀.1‖ = ‖z₀.1‖ := by
          rw [norm_mul, norm_pow, crystRoot, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
        calc ‖latticePt L a' b'‖
            = ‖(crystRoot L ^ (k' : ℕ) * z₀.1 + latticePt L a' b') -
                crystRoot L ^ (k' : ℕ) * z₀.1‖ := by ring_nf
          _ ≤ ‖crystRoot L ^ (k' : ℕ) * z₀.1 + latticePt L a' b'‖ +
                ‖crystRoot L ^ (k' : ℕ) * z₀.1‖ := norm_sub_le _ _
          _ = ‖leftOpApply (u * y) z₀.1‖ + ‖z₀.1‖ := by rw [← hyz, hnorm_rot]
          _ ≤ (1 + r) + (1 + r) := add_le_add (hD_bound _ hmemD) (hD_bound z₀.1 z₀.2)
          _ = B := by dsimp [B]; ring
      exact ⟨⟨(k', a', b'), hfF⟩, h0⟩
    have hstep_npow : ∀ (u : (Equiv.Perm ℂ)ᵐᵒᵖ) (y : (Equiv.Perm ℂ)ᵐᵒᵖ) (m : ℕ),
        u ∈ twoDiskGroupComplex n₁ n₂ r r →
        y ∈ ({complexLeftGen r n₁, complexRightGen r n₂} : Set ((Equiv.Perm ℂ)ᵐᵒᵖ)) →
        (∀ c : Cell, ∃ f : F, ∀ z : D, sig z = c.1 →
          leftOpApply u z.1 = crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2) →
        ∀ c : Cell, ∃ f' : F, ∀ z : D, sig z = c.1 →
          leftOpApply (u * y ^ m) z.1 =
            crystRoot L ^ (f'.1.1 : ℕ) * z.1 + latticePt L f'.1.2.1 f'.1.2.2 := by
      intro u y m hu hy ihu
      induction m with
      | zero => simpa using ihu
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc]
        exact hstep_gen (u * y ^ m) y
          (Subgroup.mul_mem _ hu (Subgroup.pow_mem _ (hgen_mem y hy) m)) hy ihm
    let Good : (Equiv.Perm ℂ)ᵐᵒᵖ → Prop := fun u ↦
      u ∈ twoDiskGroupComplex n₁ n₂ r r ∧
        ∀ c : Cell, ∃ f : F, ∀ z : D, sig z = c.1 →
          leftOpApply u z.1 = crystRoot L ^ (f.1.1 : ℕ) * z.1 + latticePt L f.1.2.1 f.1.2.2
    have hleft_right : ∀ v ∈ twoDiskGroupComplex n₁ n₂ r r,
        (∀ u, Good u → Good (u * v)) ∧ (∀ u, Good u → Good (u * v⁻¹)) := by
      intro v hv
      rw [twoDiskGroupComplex_def] at hv
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · rintro y (rfl | rfl)
        · refine ⟨fun u ihu ↦ ⟨Subgroup.mul_mem _ ihu.1 (complexLeftGen_mem n₁ n₂ r r),
              hstep_gen u (complexLeftGen r n₁) ihu.1 (by simp) ihu.2⟩, fun u ihu ↦ ?_⟩
          have hinv : (complexLeftGen r n₁)⁻¹ = complexLeftGen r n₁ ^ (n₁ - 1) := by
            have hpow := complexLeftGen_pow_self r n₁
            conv_lhs at hpow => arg 2; rw [← Nat.sub_add_cancel hn₁]
            rw [pow_succ'] at hpow
            exact inv_eq_of_mul_eq_one_right hpow
          rw [hinv]
          exact ⟨Subgroup.mul_mem _ ihu.1 (Subgroup.pow_mem _ (complexLeftGen_mem n₁ n₂ r r) _),
            hstep_npow u (complexLeftGen r n₁) (n₁ - 1) ihu.1 (by simp) ihu.2⟩
        · refine ⟨fun u ihu ↦ ⟨Subgroup.mul_mem _ ihu.1 (complexRightGen_mem n₁ n₂ r r),
              hstep_gen u (complexRightGen r n₂) ihu.1 (by simp) ihu.2⟩, fun u ihu ↦ ?_⟩
          have hinv : (complexRightGen r n₂)⁻¹ = complexRightGen r n₂ ^ (n₂ - 1) := by
            have hpow := complexRightGen_pow_self r n₂
            conv_lhs at hpow => arg 2; rw [← Nat.sub_add_cancel hn₂]
            rw [pow_succ'] at hpow
            exact inv_eq_of_mul_eq_one_right hpow
          rw [hinv]
          exact ⟨Subgroup.mul_mem _ ihu.1 (Subgroup.pow_mem _ (complexRightGen_mem n₁ n₂ r r) _),
            hstep_npow u (complexRightGen r n₂) (n₂ - 1) ihu.1 (by simp) ihu.2⟩
      · exact ⟨fun u ihu ↦ by simpa using ihu, fun u ihu ↦ by simpa using ihu⟩
      · intro w₁ w₂ _ _ ih₁ ih₂
        refine ⟨fun u ihu ↦ ?_, fun u ihu ↦ ?_⟩
        · rw [← mul_assoc]
          exact ih₂.1 (u * w₁) (ih₁.1 u ihu)
        · rw [mul_inv_rev, ← mul_assoc]
          exact ih₁.2 (u * w₂⁻¹) (ih₂.2 u ihu)
      · intro w _ ih
        exact ⟨ih.2, fun u ihu ↦ by simpa using ih.1 u ihu⟩
    intro g hg
    have h0F : ((0 : Fin L), (0 : ℤ), (0 : ℤ)) ∈ F := by
      simp [F, latticePt_zero, B]
      linarith
    have hid : Good 1 :=
      ⟨Subgroup.one_mem _, fun _ ↦ ⟨⟨(0, 0, 0), h0F⟩, fun z _ ↦ by simp [latticePt_zero]⟩⟩
    simpa [Good] using ((hleft_right g hg).1 1 hid).2
  choose φ hφ using fun (g : twoDiskGroupComplex n₁ n₂ r r) (c : Cell) ↦ hpos_word g.1 g.2 c
  refine Finite.of_injective φ ?_
  intro g₁ g₂ hφ_eq
  apply Subtype.ext
  apply ext_leftOpApply
  intro z
  by_cases hzD : z ∈ D
  · let c : Cell := ⟨sig ⟨z, hzD⟩, ⟨⟨z, hzD⟩, rfl⟩⟩
    have h1 := hφ g₁ c ⟨z, hzD⟩ rfl
    have h2 := hφ g₂ c ⟨z, hzD⟩ rfl
    rw [h1, h2, congrFun hφ_eq c]
  · rw [(hD_inv g₁.1 g₁.2).2 z hzD, (hD_inv g₂.1 g₂.2).2 z hzD]

end CrystallographicFinite

end Papers.arxiv_2302_12950

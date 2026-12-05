module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajai Choudhry, Bibekananda Maji, "Finite
   sequences of integers expressible as sums of two squares", arXiv:2310.13317,
   https://arxiv.org/abs/2310.13317. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13317.Defs

/-!
# Infinitely Many Sums of Two Nonzero Squares with Arbitrary Shifts

Formalizes Section 2 (`\label{Mainth}`, Theorem 1 `\label{Thmhk}`) of Ajai Choudhry and
Bibekananda Maji, *Finite sequences of integers expressible as sums of two squares*
(`arXiv:2310.13317`).

## Main declarations

* `Papers.arxiv_2310_13317.thm1_arbitrary_diffs`: Theorem 1, showing that for
  arbitrary integers `h` and `k`, there exist infinitely many integers `n` such that `n`, `n + h`,
  and `n + k` are all expressible as sums of squares of two nonzero integers.

## Source correspondence

* Section 2 (`main.tex`, lines 79–138): Theorem 1 and Cases (i), (ii), (iii).
-/

@[expose] public section

namespace Papers.arxiv_2310_13317

/-! ### Auxiliary cubic growth lemmas -/

/-- A cubic polynomial with strictly positive leading coefficient is eventually at least `r`. -/
private theorem pos_cubic_eventually_ge (c₃ c₂ c₁ c₀ : ℤ) (hc₃ : 0 < c₃) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (r : ℤ) ≤ c₃ * (r : ℤ) ^ 3 + c₂ * (r : ℤ) ^ 2 + c₁ * (r : ℤ) + c₀ ∧
      0 < c₃ * (r : ℤ) ^ 3 + c₂ * (r : ℤ) ^ 2 + c₁ * (r : ℤ) + c₀ := by
  refine ⟨c₂.natAbs + c₁.natAbs + c₀.natAbs + 2, fun r hr => ?_⟩
  have hr_ge : (c₂.natAbs : ℤ) + (c₁.natAbs : ℤ) + (c₀.natAbs : ℤ) + 2 ≤ (r : ℤ) := by
    exact_mod_cast hr
  have hr_pos : (0 : ℤ) < (r : ℤ) := by linarith
  have hc₃_ge : 1 ≤ c₃ := by omega
  have hr2_ge : (1 : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
  have h1 : (r : ℤ) ^ 3 ≤ c₃ * (r : ℤ) ^ 3 := by
    have hr3_nonneg : (0 : ℤ) ≤ (r : ℤ) ^ 3 := by positivity
    nlinarith
  have h2 : -(c₂.natAbs : ℤ) * (r : ℤ) ^ 2 ≤ c₂ * (r : ℤ) ^ 2 := by
    have : -(c₂.natAbs : ℤ) ≤ c₂ := by omega
    nlinarith [sq_nonneg (r : ℤ)]
  have h3 : -(c₁.natAbs : ℤ) * (r : ℤ) ≤ c₁ * (r : ℤ) := by
    have : -(c₁.natAbs : ℤ) ≤ c₁ := by omega
    nlinarith
  have h4 : -(c₀.natAbs : ℤ) ≤ c₀ := by omega
  have h5 : ((c₂.natAbs : ℤ) + (c₁.natAbs : ℤ) + (c₀.natAbs : ℤ) + 2) * (r : ℤ) ^ 2 ≤
      (r : ℤ) ^ 3 := by
    nlinarith [sq_nonneg (r : ℤ)]
  have h6 : (c₁.natAbs : ℤ) * (r : ℤ) ≤ (c₁.natAbs : ℤ) * (r : ℤ) ^ 2 := by
    have : (r : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
    nlinarith [Int.natCast_nonneg c₁.natAbs]
  have h7 : (c₀.natAbs : ℤ) ≤ (c₀.natAbs : ℤ) * (r : ℤ) ^ 2 := by
    nlinarith [Int.natCast_nonneg c₀.natAbs]
  have h8 : (r : ℤ) ≤ 2 * (r : ℤ) ^ 2 := by nlinarith
  have hbound : (r : ℤ) ≤ c₃ * (r : ℤ) ^ 3 + c₂ * (r : ℤ) ^ 2 + c₁ * (r : ℤ) + c₀ := by
    linarith
  exact ⟨hbound, by linarith⟩

/-- A cubic polynomial with strictly negative leading coefficient is eventually at most `-r`. -/
private theorem neg_cubic_eventually_le (c₃ c₂ c₁ c₀ : ℤ) (hc₃ : c₃ < 0) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      c₃ * (r : ℤ) ^ 3 + c₂ * (r : ℤ) ^ 2 + c₁ * (r : ℤ) + c₀ ≤ -(r : ℤ) ∧
      c₃ * (r : ℤ) ^ 3 + c₂ * (r : ℤ) ^ 2 + c₁ * (r : ℤ) + c₀ < 0 := by
  obtain ⟨R, hR⟩ := pos_cubic_eventually_ge (-c₃) (-c₂) (-c₁) (-c₀) (by omega)
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hR r hr
  exact ⟨by linarith, by linarith⟩

/-- Common asymptotic-infinitude criterion: if a polynomial family `(x(r), y(r), u₁(r), u₂(r),
v₁(r), v₂(r))` solves the linear system with nonzero determinant `d` and all six coordinates are
eventually nonzero with `r ≤ x(r)`, then infinitely many integers `n` satisfy `IsSumTwoNonzeroSq` at
`n`, `n + h`, and `n + k`. -/
private theorem infinite_of_cubic_ansatz {h k d : ℤ} (hd : d ≠ 0)
    (xOf yOf u1 u2 v1 v2 : ℕ → ℤ)
    (hx_pos : ∃ R₁ : ℕ, ∀ r : ℕ, R₁ ≤ r → (r : ℤ) ≤ xOf r ∧ xOf r ≠ 0)
    (hy_ne : ∃ R₂ : ℕ, ∀ r : ℕ, R₂ ≤ r → yOf r ≠ 0)
    (hxu_ne : ∃ R₃ : ℕ, ∀ r : ℕ, R₃ ≤ r → xOf r + u1 r ≠ 0)
    (hyu_ne : ∃ R₄ : ℕ, ∀ r : ℕ, R₄ ≤ r → yOf r + u2 r ≠ 0)
    (hxv_ne : ∃ R₅ : ℕ, ∀ r : ℕ, R₅ ≤ r → xOf r + v1 r ≠ 0)
    (hyv_ne : ∃ R₆ : ℕ, ∀ r : ℕ, R₆ ≤ r → yOf r + v2 r ≠ 0)
    (hdet : ∀ r : ℕ, u1 r * v2 r - u2 r * v1 r = d)
    (hx_num : ∀ r : ℕ, xNum h k (u1 r) (u2 r) (v1 r) (v2 r) = 2 * d * xOf r)
    (hy_num : ∀ r : ℕ, yNum h k (u1 r) (u2 r) (v1 r) (v2 r) = 2 * d * yOf r) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  obtain ⟨R₁, hR₁⟩ := hx_pos
  obtain ⟨R₂, hR₂⟩ := hy_ne
  obtain ⟨R₃, hR₃⟩ := hxu_ne
  obtain ⟨R₄, hR₄⟩ := hyu_ne
  obtain ⟨R₅, hR₅⟩ := hxv_ne
  obtain ⟨R₆, hR₆⟩ := hyv_ne
  apply set_infinite_of_unbounded_above
  intro B
  let r : ℕ := max (max R₁ R₂) (max (max R₃ R₄) (max (max R₅ R₆) (B.natAbs + 1)))
  have hr₁ : R₁ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr₂ : R₂ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr₃ : R₃ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hr₄ : R₄ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hr₅ : R₅ ≤ r :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hr₆ : R₆ ≤ r :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hrB : B.natAbs + 1 ≤ r :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsys := linear_system_identities
    (u₁ := u1 r) (u₂ := u2 r) (v₁ := v1 r) (v₂ := v2 r) (x := xOf r) (y := yOf r)
    (by rw [hdet]; exact hd)
    (by rw [hdet]; exact hx_num r)
    (by rw [hdet]; exact hy_num r)
  refine ⟨xOf r ^ 2 + yOf r ^ 2,
    ⟨isSumTwoNonzeroSq_of_ne_zero (hR₁ r hr₁).2 (hR₂ r hr₂) rfl,
     isSumTwoNonzeroSq_of_ne_zero (hR₃ r hr₃) (hR₄ r hr₄) hsys.1,
     isSumTwoNonzeroSq_of_ne_zero (hR₅ r hr₅) (hR₆ r hr₆) hsys.2⟩, ?_⟩
  have hr_gt_B : B < (r : ℤ) := by
    have : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
    have : (B.natAbs : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast hrB
    omega
  have hx_ge : (r : ℤ) ≤ xOf r := (hR₁ r hr₁).1
  have hr_sq : (r : ℤ) ≤ xOf r ^ 2 := by nlinarith [sq_nonneg (r : ℤ)]
  have hy_sq : (0 : ℤ) ≤ yOf r ^ 2 := sq_nonneg (yOf r)
  linarith

/-! ### Divisibility lemmas for Cases (i), (ii), (iii-a), and (iii-b) -/

/-- Case (i): when `h, k` are both odd and `f, g, t` are all even, `2` divides `xNum` and `yNum`
under `\eqref{valuvtry1}`. -/
private theorem case1_even_nums {h k f g t : ℤ}
    (hh : h % 2 = 1) (hk : k % 2 = 1) (hf : f % 2 = 0) (hg : g % 2 = 0) (ht : t % 2 = 0) :
    2 ∣ xNum h k (u1Ansatz1 f t) (u2Ansatz1 t) (v1Ansatz1 f g t) (v2Ansatz1 g t) ∧
      2 ∣ yNum h k (u1Ansatz1 f t) (u2Ansatz1 t) (v1Ansatz1 f g t) (v2Ansatz1 g t) := by
  obtain ⟨a, rfl⟩ : ∃ a, h = 2 * a + 1 := ⟨h / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, f = 2 * p := ⟨f / 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = 2 * q := ⟨g / 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
  constructor
  · rw [xNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    ring_nf
    omega
  · rw [yNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    ring_nf
    omega

/-- Case (ii): when `h` is even, `k` is odd, `f, g` are even, and `t` is odd, `2` divides `xNum`
and `yNum` under `\eqref{valuvtry1}`. -/
private theorem case2_even_nums {h k f g t : ℤ}
    (hh : h % 2 = 0) (hk : k % 2 = 1) (hf : f % 2 = 0) (hg : g % 2 = 0) (ht : t % 2 = 1) :
    2 ∣ xNum h k (u1Ansatz1 f t) (u2Ansatz1 t) (v1Ansatz1 f g t) (v2Ansatz1 g t) ∧
      2 ∣ yNum h k (u1Ansatz1 f t) (u2Ansatz1 t) (v1Ansatz1 f g t) (v2Ansatz1 g t) := by
  obtain ⟨a, rfl⟩ : ∃ a, h = 2 * a := ⟨h / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, f = 2 * p := ⟨f / 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = 2 * q := ⟨g / 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
  constructor
  · rw [xNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    ring_nf
    omega
  · rw [yNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    ring_nf
    omega

/-- Case (iii-a): when `h ≡ 2 (mod 4)`, `k ≡ 0 (mod 4)`, `f, g` are even, and `t` is odd,
`4` divides `xNum` and `yNum` under `\eqref{valuvtry2}`. -/
private theorem case3a_four_dvd_nums {h k f g t : ℤ}
    (hh : h % 4 = 2) (hk : k % 4 = 0) (hf : f % 2 = 0) (hg : g % 2 = 0) (ht : t % 2 = 1) :
    4 ∣ xNum h k (u1Ansatz2 f t) (u2Ansatz2 t) (v1Ansatz2 f g t) (v2Ansatz2 g t) ∧
      4 ∣ yNum h k (u1Ansatz2 f t) (u2Ansatz2 t) (v1Ansatz2 f g t) (v2Ansatz2 g t) := by
  obtain ⟨a, rfl⟩ : ∃ a, h = 4 * a + 2 := ⟨h / 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b := ⟨k / 4, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, f = 2 * p := ⟨f / 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = 2 * q := ⟨g / 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
  constructor
  · rw [xNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
    ring_nf
    omega
  · rw [yNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
    ring_nf
    omega

/-- Case (iii-b): when `h ≡ 2 (mod 4)`, `k ≡ 2 (mod 4)`, `f ≡ 2 (mod 4)`, `g ≡ 1 (mod 4)`, and
`t ≡ 1 (mod 4)`, `4` divides `xNum` and `yNum` under `\eqref{valuvtry2}`. -/
private theorem case3b_four_dvd_nums {h k f g t : ℤ}
    (hh : h % 4 = 2) (hk : k % 4 = 2) (hf : f % 4 = 2) (hg : g % 4 = 1) (ht : t % 4 = 1) :
    4 ∣ xNum h k (u1Ansatz2 f t) (u2Ansatz2 t) (v1Ansatz2 f g t) (v2Ansatz2 g t) ∧
      4 ∣ yNum h k (u1Ansatz2 f t) (u2Ansatz2 t) (v1Ansatz2 f g t) (v2Ansatz2 g t) := by
  obtain ⟨a, rfl⟩ : ∃ a, h = 4 * a + 2 := ⟨h / 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b + 2 := ⟨k / 4, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, f = 4 * p + 2 := ⟨f / 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = 4 * q + 1 := ⟨g / 4, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
  constructor
  · rw [xNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
    ring_nf
    omega
  · rw [yNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
    ring_nf
    omega

/-! ### Infinitude in each of the four primitive parity / modulo-4 regimes -/

/-- Infinitely many solutions in Case (i) (`h % 2 = 1`, `k % 2 = 1`) via `(f, g, t) = (2, 2, 2r)`.
-/
private theorem infinitely_many_case1 {h k : ℤ} (hh : h % 2 = 1) (hk : k % 2 = 1) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  let xOf (r : ℕ) : ℤ :=
    xNum h k (u1Ansatz1 2 (2 * r)) (u2Ansatz1 (2 * r))
      (v1Ansatz1 2 2 (2 * r)) (v2Ansatz1 2 (2 * r)) / 2
  let yOf (r : ℕ) : ℤ :=
    yNum h k (u1Ansatz1 2 (2 * r)) (u2Ansatz1 (2 * r))
      (v1Ansatz1 2 2 (2 * r)) (v2Ansatz1 2 (2 * r)) / 2
  have hx_form : ∀ r : ℕ, xOf r =
      40 * (r : ℤ) ^ 3 + 46 * (r : ℤ) ^ 2 + (2 * h - k + 11) * (r : ℤ) + ((h - 1) / 2) := by
    intro r
    have hpoly : xNum h k (u1Ansatz1 2 (2 * (r : ℤ))) (u2Ansatz1 (2 * (r : ℤ)))
        (v1Ansatz1 2 2 (2 * (r : ℤ))) (v2Ansatz1 2 (2 * (r : ℤ))) =
        2 * (40 * (r : ℤ) ^ 3 + 46 * (r : ℤ) ^ 2 +
          (2 * h - k + 11) * (r : ℤ) + ((h - 1) / 2)) := by
      rw [xNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
      obtain ⟨a, rfl⟩ : ∃ a, h = 2 * a + 1 := ⟨h / 2, by omega⟩
      have ha : (2 * a + 1 - 1) / 2 = a := by omega
      rw [ha]; ring
    dsimp only [xOf]
    omega
  have hy_form : ∀ r : ℕ, yOf r =
      (-80) * (r : ℤ) ^ 3 + (-112) * (r : ℤ) ^ 2 +
        (-4 * h + 2 * k - 50) * (r : ℤ) + (-2 * h + (k - 13) / 2) := by
    intro r
    have hpoly : yNum h k (u1Ansatz1 2 (2 * (r : ℤ))) (u2Ansatz1 (2 * (r : ℤ)))
        (v1Ansatz1 2 2 (2 * (r : ℤ))) (v2Ansatz1 2 (2 * (r : ℤ))) =
        2 * ((-80) * (r : ℤ) ^ 3 + (-112) * (r : ℤ) ^ 2 +
          (-4 * h + 2 * k - 50) * (r : ℤ) + (-2 * h + (k - 13) / 2)) := by
      rw [yNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
      obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
      have hb : (2 * b + 1 - 13) / 2 = b - 6 := by omega
      rw [hb]; ring
    dsimp only [yOf]
    omega
  obtain ⟨R₁, hR₁⟩ := pos_cubic_eventually_ge 40 46 (2 * h - k + 11) ((h - 1) / 2) (by omega)
  obtain ⟨R₂, hR₂⟩ := neg_cubic_eventually_le (-80) (-112) (-4 * h + 2 * k - 50)
    (-2 * h + (k - 13) / 2) (by omega)
  obtain ⟨R₃, hR₃⟩ := pos_cubic_eventually_ge 40 46 (2 * h - k + 15) ((h - 1) / 2 + 1) (by omega)
  obtain ⟨R₄, hR₄⟩ := neg_cubic_eventually_le (-80) (-112) (-4 * h + 2 * k - 48)
    (-2 * h + (k - 13) / 2) (by omega)
  obtain ⟨R₅, hR₅⟩ := pos_cubic_eventually_ge 40 46 (2 * h - k + 19) ((h - 1) / 2 + 4) (by omega)
  obtain ⟨R₆, hR₆⟩ := neg_cubic_eventually_le (-80) (-112) (-4 * h + 2 * k - 46)
    (-2 * h + (k - 13) / 2 + 1) (by omega)
  refine infinite_of_cubic_ansatz one_ne_zero xOf yOf
    (fun r => u1Ansatz1 2 (2 * r)) (fun r => u2Ansatz1 (2 * r))
    (fun r => v1Ansatz1 2 2 (2 * r)) (fun r => v2Ansatz1 2 (2 * r))
    ⟨R₁, fun r hr => by rw [hx_form]; exact ⟨(hR₁ r hr).1, (hR₁ r hr).2.ne'⟩⟩
    ⟨R₂, fun r hr => by rw [hy_form]; exact (hR₂ r hr).2.ne⟩
    ⟨R₃, fun r hr => by
      have heq : xOf r + u1Ansatz1 2 (2 * (r : ℤ)) =
          40 * (r : ℤ) ^ 3 + 46 * (r : ℤ) ^ 2 +
            (2 * h - k + 15) * (r : ℤ) + ((h - 1) / 2 + 1) := by
        rw [hx_form, u1Ansatz1_def]; ring
      rw [heq]; exact (hR₃ r hr).2.ne'⟩
    ⟨R₄, fun r hr => by
      have heq : yOf r + u2Ansatz1 (2 * (r : ℤ)) =
          (-80) * (r : ℤ) ^ 3 + (-112) * (r : ℤ) ^ 2 +
            (-4 * h + 2 * k - 48) * (r : ℤ) + (-2 * h + (k - 13) / 2) := by
        rw [hy_form, u2Ansatz1_def]; ring
      rw [heq]; exact (hR₄ r hr).2.ne⟩
    ⟨R₅, fun r hr => by
      have heq : xOf r + v1Ansatz1 2 2 (2 * (r : ℤ)) =
          40 * (r : ℤ) ^ 3 + 46 * (r : ℤ) ^ 2 +
            (2 * h - k + 19) * (r : ℤ) + ((h - 1) / 2 + 4) := by
        rw [hx_form, v1Ansatz1_def]; ring
      rw [heq]; exact (hR₅ r hr).2.ne'⟩
    ⟨R₆, fun r hr => by
      have heq : yOf r + v2Ansatz1 2 (2 * (r : ℤ)) =
          (-80) * (r : ℤ) ^ 3 + (-112) * (r : ℤ) ^ 2 +
            (-4 * h + 2 * k - 46) * (r : ℤ) + (-2 * h + (k - 13) / 2 + 1) := by
        rw [hy_form, v2Ansatz1_def]; ring
      rw [heq]; exact (hR₆ r hr).2.ne⟩
    (fun r => det_ansatz1 2 2 (2 * r))
    (fun r => by
      obtain ⟨q, hq⟩ := (case1_even_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ)) hh hk rfl rfl (by omega)).1
      dsimp only [xOf]; rw [hq]; omega)
    (fun r => by
      obtain ⟨q, hq⟩ := (case1_even_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ)) hh hk rfl rfl (by omega)).2
      dsimp only [yOf]; rw [hq]; omega)

/-- Infinitely many solutions in Case (ii) (`h % 2 = 0`, `k % 2 = 1`) via
`(f, g, t) = (2, 2, 2r + 1)`. -/
private theorem infinitely_many_case2 {h k : ℤ} (hh : h % 2 = 0) (hk : k % 2 = 1) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  let xOf (r : ℕ) : ℤ :=
    xNum h k (u1Ansatz1 2 (2 * r + 1)) (u2Ansatz1 (2 * r + 1))
      (v1Ansatz1 2 2 (2 * r + 1)) (v2Ansatz1 2 (2 * r + 1)) / 2
  let yOf (r : ℕ) : ℤ :=
    yNum h k (u1Ansatz1 2 (2 * r + 1)) (u2Ansatz1 (2 * r + 1))
      (v1Ansatz1 2 2 (2 * r + 1)) (v2Ansatz1 2 (2 * r + 1)) / 2
  have hx_form : ∀ r : ℕ, xOf r =
      40 * (r : ℤ) ^ 3 + 106 * (r : ℤ) ^ 2 +
        (2 * h - k + 87) * (r : ℤ) + ((3 * h - k + 43) / 2) := by
    intro r
    have hpoly : xNum h k (u1Ansatz1 2 (2 * (r : ℤ) + 1)) (u2Ansatz1 (2 * (r : ℤ) + 1))
        (v1Ansatz1 2 2 (2 * (r : ℤ) + 1)) (v2Ansatz1 2 (2 * (r : ℤ) + 1)) =
        2 * (40 * (r : ℤ) ^ 3 + 106 * (r : ℤ) ^ 2 +
          (2 * h - k + 87) * (r : ℤ) + ((3 * h - k + 43) / 2)) := by
      rw [xNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
      obtain ⟨a, rfl⟩ : ∃ a, h = 2 * a := ⟨h / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
      have hab : (3 * (2 * a) - (2 * b + 1) + 43) / 2 = 3 * a - b + 21 := by omega
      rw [hab]; ring
    dsimp only [xOf]
    omega
  have hy_form : ∀ r : ℕ, yOf r =
      (-80) * (r : ℤ) ^ 3 + (-232) * (r : ℤ) ^ 2 +
        (-4 * h + 2 * k - 222) * (r : ℤ) + (-4 * h + (3 * k - 139) / 2) := by
    intro r
    have hpoly : yNum h k (u1Ansatz1 2 (2 * (r : ℤ) + 1)) (u2Ansatz1 (2 * (r : ℤ) + 1))
        (v1Ansatz1 2 2 (2 * (r : ℤ) + 1)) (v2Ansatz1 2 (2 * (r : ℤ) + 1)) =
        2 * ((-80) * (r : ℤ) ^ 3 + (-232) * (r : ℤ) ^ 2 +
          (-4 * h + 2 * k - 222) * (r : ℤ) + (-4 * h + (3 * k - 139) / 2)) := by
      rw [yNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
      obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 1 := ⟨k / 2, by omega⟩
      have hb : (3 * (2 * b + 1) - 139) / 2 = 3 * b - 68 := by omega
      rw [hb]; ring
    dsimp only [yOf]
    omega
  obtain ⟨R₁, hR₁⟩ := pos_cubic_eventually_ge 40 106 (2 * h - k + 87)
    ((3 * h - k + 43) / 2) (by omega)
  obtain ⟨R₂, hR₂⟩ := neg_cubic_eventually_le (-80) (-232) (-4 * h + 2 * k - 222)
    (-4 * h + (3 * k - 139) / 2) (by omega)
  obtain ⟨R₃, hR₃⟩ := pos_cubic_eventually_ge 40 106 (2 * h - k + 91)
    ((3 * h - k + 43) / 2 + 3) (by omega)
  obtain ⟨R₄, hR₄⟩ := neg_cubic_eventually_le (-80) (-232) (-4 * h + 2 * k - 220)
    (-4 * h + (3 * k - 139) / 2 + 1) (by omega)
  obtain ⟨R₅, hR₅⟩ := pos_cubic_eventually_ge 40 106 (2 * h - k + 95)
    ((3 * h - k + 43) / 2 + 8) (by omega)
  obtain ⟨R₆, hR₆⟩ := neg_cubic_eventually_le (-80) (-232) (-4 * h + 2 * k - 218)
    (-4 * h + (3 * k - 139) / 2 + 3) (by omega)
  refine infinite_of_cubic_ansatz one_ne_zero xOf yOf
    (fun r => u1Ansatz1 2 (2 * r + 1)) (fun r => u2Ansatz1 (2 * r + 1))
    (fun r => v1Ansatz1 2 2 (2 * r + 1)) (fun r => v2Ansatz1 2 (2 * r + 1))
    ⟨R₁, fun r hr => by rw [hx_form]; exact ⟨(hR₁ r hr).1, (hR₁ r hr).2.ne'⟩⟩
    ⟨R₂, fun r hr => by rw [hy_form]; exact (hR₂ r hr).2.ne⟩
    ⟨R₃, fun r hr => by
      have heq : xOf r + u1Ansatz1 2 (2 * (r : ℤ) + 1) =
          40 * (r : ℤ) ^ 3 + 106 * (r : ℤ) ^ 2 +
            (2 * h - k + 91) * (r : ℤ) + ((3 * h - k + 43) / 2 + 3) := by
        rw [hx_form, u1Ansatz1_def]; ring
      rw [heq]; exact (hR₃ r hr).2.ne'⟩
    ⟨R₄, fun r hr => by
      have heq : yOf r + u2Ansatz1 (2 * (r : ℤ) + 1) =
          (-80) * (r : ℤ) ^ 3 + (-232) * (r : ℤ) ^ 2 +
            (-4 * h + 2 * k - 220) * (r : ℤ) + (-4 * h + (3 * k - 139) / 2 + 1) := by
        rw [hy_form, u2Ansatz1_def]; ring
      rw [heq]; exact (hR₄ r hr).2.ne⟩
    ⟨R₅, fun r hr => by
      have heq : xOf r + v1Ansatz1 2 2 (2 * (r : ℤ) + 1) =
          40 * (r : ℤ) ^ 3 + 106 * (r : ℤ) ^ 2 +
            (2 * h - k + 95) * (r : ℤ) + ((3 * h - k + 43) / 2 + 8) := by
        rw [hx_form, v1Ansatz1_def]; ring
      rw [heq]; exact (hR₅ r hr).2.ne'⟩
    ⟨R₆, fun r hr => by
      have heq : yOf r + v2Ansatz1 2 (2 * (r : ℤ) + 1) =
          (-80) * (r : ℤ) ^ 3 + (-232) * (r : ℤ) ^ 2 +
            (-4 * h + 2 * k - 218) * (r : ℤ) + (-4 * h + (3 * k - 139) / 2 + 3) := by
        rw [hy_form, v2Ansatz1_def]; ring
      rw [heq]; exact (hR₆ r hr).2.ne⟩
    (fun r => det_ansatz1 2 2 (2 * r + 1))
    (fun r => by
      obtain ⟨q, hq⟩ := (case2_even_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ) + 1) hh hk rfl rfl (by omega)).1
      dsimp only [xOf]; rw [hq]; omega)
    (fun r => by
      obtain ⟨q, hq⟩ := (case2_even_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ) + 1) hh hk rfl rfl (by omega)).2
      dsimp only [yOf]; rw [hq]; omega)

/-- Infinitely many solutions in Case (iii-a) (`h % 4 = 2`, `k % 4 = 0`) via
`(f, g, t) = (2, 2, 2r+1)` under Ansatz 2. -/
private theorem infinitely_many_case3a {h k : ℤ} (hh : h % 4 = 2) (hk : k % 4 = 0) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  let xOf (r : ℕ) : ℤ :=
    xNum h k (u1Ansatz2 2 (2 * r + 1)) (u2Ansatz2 (2 * r + 1))
      (v1Ansatz2 2 2 (2 * r + 1)) (v2Ansatz2 2 (2 * r + 1)) / 4
  let yOf (r : ℕ) : ℤ :=
    yNum h k (u1Ansatz2 2 (2 * r + 1)) (u2Ansatz2 (2 * r + 1))
      (v1Ansatz2 2 2 (2 * r + 1)) (v2Ansatz2 2 (2 * r + 1)) / 4
  have hx_form : ∀ r : ℕ, xOf r =
      20 * (r : ℤ) ^ 3 + 68 * (r : ℤ) ^ 2 +
        (h - k / 2 + 68) * (r : ℤ) + (h - k / 4 + 19) := by
    intro r
    have hpoly : xNum h k (u1Ansatz2 2 (2 * (r : ℤ) + 1)) (u2Ansatz2 (2 * (r : ℤ) + 1))
        (v1Ansatz2 2 2 (2 * (r : ℤ) + 1)) (v2Ansatz2 2 (2 * (r : ℤ) + 1)) =
        4 * (20 * (r : ℤ) ^ 3 + 68 * (r : ℤ) ^ 2 +
          (h - k / 2 + 68) * (r : ℤ) + (h - k / 4 + 19)) := by
      rw [xNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
      obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b := ⟨k / 4, by omega⟩
      have hk2 : (4 * b) / 2 = 2 * b := by omega
      have hk4 : (4 * b) / 4 = b := by omega
      rw [hk2, hk4]; ring
    dsimp only [xOf]
    omega
  have hy_form : ∀ r : ℕ, yOf r =
      (-40) * (r : ℤ) ^ 3 + (-146) * (r : ℤ) ^ 2 +
        (-2 * h + k - 170) * (r : ℤ) + ((-5 * h + 3 * (k / 2) - 124) / 2) := by
    intro r
    have hpoly : yNum h k (u1Ansatz2 2 (2 * (r : ℤ) + 1)) (u2Ansatz2 (2 * (r : ℤ) + 1))
        (v1Ansatz2 2 2 (2 * (r : ℤ) + 1)) (v2Ansatz2 2 (2 * (r : ℤ) + 1)) =
        4 * ((-40) * (r : ℤ) ^ 3 + (-146) * (r : ℤ) ^ 2 +
          (-2 * h + k - 170) * (r : ℤ) + ((-5 * h + 3 * (k / 2) - 124) / 2)) := by
      rw [yNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
      obtain ⟨a, rfl⟩ : ∃ a, h = 4 * a + 2 := ⟨h / 4, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b := ⟨k / 4, by omega⟩
      have hk2 : (4 * b) / 2 = 2 * b := by omega
      have hdiv : (-5 * (4 * a + 2) + 3 * (2 * b) - 124) / 2 = -10 * a + 3 * b - 67 := by omega
      rw [hk2, hdiv]; ring
    dsimp only [yOf]
    omega
  obtain ⟨R₁, hR₁⟩ := pos_cubic_eventually_ge 20 68 (h - k / 2 + 68)
    (h - k / 4 + 19) (by omega)
  obtain ⟨R₂, hR₂⟩ := neg_cubic_eventually_le (-40) (-146) (-2 * h + k - 170)
    ((-5 * h + 3 * (k / 2) - 124) / 2) (by omega)
  obtain ⟨R₃, hR₃⟩ := pos_cubic_eventually_ge 20 68 (h - k / 2 + 72)
    (h - k / 4 + 22) (by omega)
  obtain ⟨R₄, hR₄⟩ := neg_cubic_eventually_le (-40) (-146) (-2 * h + k - 168)
    ((-5 * h + 3 * (k / 2) - 124) / 2 + 1) (by omega)
  obtain ⟨R₅, hR₅⟩ := pos_cubic_eventually_ge 20 68 (h - k / 2 + 76)
    (h - k / 4 + 29) (by omega)
  obtain ⟨R₆, hR₆⟩ := neg_cubic_eventually_le (-40) (-146) (-2 * h + k - 166)
    ((-5 * h + 3 * (k / 2) - 124) / 2 + 4) (by omega)
  refine infinite_of_cubic_ansatz two_ne_zero xOf yOf
    (fun r => u1Ansatz2 2 (2 * r + 1)) (fun r => u2Ansatz2 (2 * r + 1))
    (fun r => v1Ansatz2 2 2 (2 * r + 1)) (fun r => v2Ansatz2 2 (2 * r + 1))
    ⟨R₁, fun r hr => by rw [hx_form]; exact ⟨(hR₁ r hr).1, (hR₁ r hr).2.ne'⟩⟩
    ⟨R₂, fun r hr => by rw [hy_form]; exact (hR₂ r hr).2.ne⟩
    ⟨R₃, fun r hr => by
      have heq : xOf r + u1Ansatz2 2 (2 * (r : ℤ) + 1) =
          20 * (r : ℤ) ^ 3 + 68 * (r : ℤ) ^ 2 +
            (h - k / 2 + 72) * (r : ℤ) + (h - k / 4 + 22) := by
        rw [hx_form, u1Ansatz2_def]; ring
      rw [heq]; exact (hR₃ r hr).2.ne'⟩
    ⟨R₄, fun r hr => by
      have heq : yOf r + u2Ansatz2 (2 * (r : ℤ) + 1) =
          (-40) * (r : ℤ) ^ 3 + (-146) * (r : ℤ) ^ 2 +
            (-2 * h + k - 168) * (r : ℤ) + ((-5 * h + 3 * (k / 2) - 124) / 2 + 1) := by
        rw [hy_form, u2Ansatz2_def]; ring
      rw [heq]; exact (hR₄ r hr).2.ne⟩
    ⟨R₅, fun r hr => by
      have heq : xOf r + v1Ansatz2 2 2 (2 * (r : ℤ) + 1) =
          20 * (r : ℤ) ^ 3 + 68 * (r : ℤ) ^ 2 +
            (h - k / 2 + 76) * (r : ℤ) + (h - k / 4 + 29) := by
        rw [hx_form, v1Ansatz2_def]; ring
      rw [heq]; exact (hR₅ r hr).2.ne'⟩
    ⟨R₆, fun r hr => by
      have heq : yOf r + v2Ansatz2 2 (2 * (r : ℤ) + 1) =
          (-40) * (r : ℤ) ^ 3 + (-146) * (r : ℤ) ^ 2 +
            (-2 * h + k - 166) * (r : ℤ) + ((-5 * h + 3 * (k / 2) - 124) / 2 + 4) := by
        rw [hy_form, v2Ansatz2_def]; ring
      rw [heq]; exact (hR₆ r hr).2.ne⟩
    (fun r => det_ansatz2 2 2 (2 * r + 1))
    (fun r => by
      obtain ⟨q, hq⟩ := (case3a_four_dvd_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ) + 1) hh hk rfl rfl (by omega)).1
      dsimp only [xOf]; rw [hq]; omega)
    (fun r => by
      obtain ⟨q, hq⟩ := (case3a_four_dvd_nums (h := h) (k := k) (f := 2) (g := 2)
        (t := 2 * (r : ℤ) + 1) hh hk rfl rfl (by omega)).2
      dsimp only [yOf]; rw [hq]; omega)

/-- Infinitely many solutions in Case (iii-b) (`h % 4 = 2`, `k % 4 = 2`) via
`(f, g, t) = (2, 5, 4r+1)` under Ansatz 2. -/
private theorem infinitely_many_case3b {h k : ℤ} (hh : h % 4 = 2) (hk : k % 4 = 2) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  let xOf (r : ℕ) : ℤ :=
    xNum h k (u1Ansatz2 2 (4 * r + 1)) (u2Ansatz2 (4 * r + 1))
      (v1Ansatz2 2 5 (4 * r + 1)) (v2Ansatz2 5 (4 * r + 1)) / 4
  let yOf (r : ℕ) : ℤ :=
    yNum h k (u1Ansatz2 2 (4 * r + 1)) (u2Ansatz2 (4 * r + 1))
      (v1Ansatz2 2 5 (4 * r + 1)) (v2Ansatz2 5 (4 * r + 1)) / 4
  have hx_form : ∀ r : ℕ, xOf r =
      1600 * (r : ℤ) ^ 3 + 1880 * (r : ℤ) ^ 2 +
        (5 * h - k + 712) * (r : ℤ) + ((7 * h - k + 340) / 4) := by
    intro r
    have hpoly : xNum h k (u1Ansatz2 2 (4 * (r : ℤ) + 1)) (u2Ansatz2 (4 * (r : ℤ) + 1))
        (v1Ansatz2 2 5 (4 * (r : ℤ) + 1)) (v2Ansatz2 5 (4 * (r : ℤ) + 1)) =
        4 * (1600 * (r : ℤ) ^ 3 + 1880 * (r : ℤ) ^ 2 +
          (5 * h - k + 712) * (r : ℤ) + ((7 * h - k + 340) / 4)) := by
      rw [xNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
      obtain ⟨a, rfl⟩ : ∃ a, h = 4 * a + 2 := ⟨h / 4, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b + 2 := ⟨k / 4, by omega⟩
      have hdiv : (7 * (4 * a + 2) - (4 * b + 2) + 340) / 4 = 7 * a - b + 88 := by omega
      rw [hdiv]; ring
    dsimp only [xOf]
    omega
  have hy_form : ∀ r : ℕ, yOf r =
      (-3200) * (r : ℤ) ^ 3 + (-4160) * (r : ℤ) ^ 2 +
        (-10 * h + 2 * k - 1804) * (r : ℤ) + ((-19 * h + 3 * k - 1040) / 4) := by
    intro r
    have hpoly : yNum h k (u1Ansatz2 2 (4 * (r : ℤ) + 1)) (u2Ansatz2 (4 * (r : ℤ) + 1))
        (v1Ansatz2 2 5 (4 * (r : ℤ) + 1)) (v2Ansatz2 5 (4 * (r : ℤ) + 1)) =
        4 * ((-3200) * (r : ℤ) ^ 3 + (-4160) * (r : ℤ) ^ 2 +
          (-10 * h + 2 * k - 1804) * (r : ℤ) + ((-19 * h + 3 * k - 1040) / 4)) := by
      rw [yNum_def, u1Ansatz2_def, u2Ansatz2_def, v1Ansatz2_def, v2Ansatz2_def]
      obtain ⟨a, rfl⟩ : ∃ a, h = 4 * a + 2 := ⟨h / 4, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = 4 * b + 2 := ⟨k / 4, by omega⟩
      have hdiv : (-19 * (4 * a + 2) + 3 * (4 * b + 2) - 1040) / 4 = -19 * a + 3 * b - 268 := by
        omega
      rw [hdiv]; ring
    dsimp only [yOf]
    omega
  obtain ⟨R₁, hR₁⟩ := pos_cubic_eventually_ge 1600 1880 (5 * h - k + 712)
    ((7 * h - k + 340) / 4) (by omega)
  obtain ⟨R₂, hR₂⟩ := neg_cubic_eventually_le (-3200) (-4160) (-10 * h + 2 * k - 1804)
    ((-19 * h + 3 * k - 1040) / 4) (by omega)
  obtain ⟨R₃, hR₃⟩ := pos_cubic_eventually_ge 1600 1880 (5 * h - k + 720)
    ((7 * h - k + 340) / 4 + 3) (by omega)
  obtain ⟨R₄, hR₄⟩ := neg_cubic_eventually_le (-3200) (-4160) (-10 * h + 2 * k - 1800)
    ((-19 * h + 3 * k - 1040) / 4 + 1) (by omega)
  obtain ⟨R₅, hR₅⟩ := pos_cubic_eventually_ge 1600 1880 (5 * h - k + 752)
    ((7 * h - k + 340) / 4 + 19) (by omega)
  obtain ⟨R₆, hR₆⟩ := neg_cubic_eventually_le (-3200) (-4160) (-10 * h + 2 * k - 1784)
    ((-19 * h + 3 * k - 1040) / 4 + 7) (by omega)
  refine infinite_of_cubic_ansatz two_ne_zero xOf yOf
    (fun r => u1Ansatz2 2 (4 * r + 1)) (fun r => u2Ansatz2 (4 * r + 1))
    (fun r => v1Ansatz2 2 5 (4 * r + 1)) (fun r => v2Ansatz2 5 (4 * r + 1))
    ⟨R₁, fun r hr => by rw [hx_form]; exact ⟨(hR₁ r hr).1, (hR₁ r hr).2.ne'⟩⟩
    ⟨R₂, fun r hr => by rw [hy_form]; exact (hR₂ r hr).2.ne⟩
    ⟨R₃, fun r hr => by
      have heq : xOf r + u1Ansatz2 2 (4 * (r : ℤ) + 1) =
          1600 * (r : ℤ) ^ 3 + 1880 * (r : ℤ) ^ 2 +
            (5 * h - k + 720) * (r : ℤ) + ((7 * h - k + 340) / 4 + 3) := by
        rw [hx_form, u1Ansatz2_def]; ring
      rw [heq]; exact (hR₃ r hr).2.ne'⟩
    ⟨R₄, fun r hr => by
      have heq : yOf r + u2Ansatz2 (4 * (r : ℤ) + 1) =
          (-3200) * (r : ℤ) ^ 3 + (-4160) * (r : ℤ) ^ 2 +
            (-10 * h + 2 * k - 1800) * (r : ℤ) + ((-19 * h + 3 * k - 1040) / 4 + 1) := by
        rw [hy_form, u2Ansatz2_def]; ring
      rw [heq]; exact (hR₄ r hr).2.ne⟩
    ⟨R₅, fun r hr => by
      have heq : xOf r + v1Ansatz2 2 5 (4 * (r : ℤ) + 1) =
          1600 * (r : ℤ) ^ 3 + 1880 * (r : ℤ) ^ 2 +
            (5 * h - k + 752) * (r : ℤ) + ((7 * h - k + 340) / 4 + 19) := by
        rw [hx_form, v1Ansatz2_def]; ring
      rw [heq]; exact (hR₅ r hr).2.ne'⟩
    ⟨R₆, fun r hr => by
      have heq : yOf r + v2Ansatz2 5 (4 * (r : ℤ) + 1) =
          (-3200) * (r : ℤ) ^ 3 + (-4160) * (r : ℤ) ^ 2 +
            (-10 * h + 2 * k - 1784) * (r : ℤ) + ((-19 * h + 3 * k - 1040) / 4 + 7) := by
        rw [hy_form, v2Ansatz2_def]; ring
      rw [heq]; exact (hR₆ r hr).2.ne⟩
    (fun r => det_ansatz2 2 5 (4 * r + 1))
    (fun r => by
      obtain ⟨q, hq⟩ := (case3b_four_dvd_nums (h := h) (k := k) (f := 2) (g := 5)
        (t := 4 * (r : ℤ) + 1) hh hk (by omega) (by omega) (by omega)).1
      dsimp only [xOf]; rw [hq]; omega)
    (fun r => by
      obtain ⟨q, hq⟩ := (case3b_four_dvd_nums (h := h) (k := k) (f := 2) (g := 5)
        (t := 4 * (r : ℤ) + 1) hh hk (by omega) (by omega) (by omega)).2
      dsimp only [yOf]; rw [hq]; omega)

/-! ### Common squared-factor reduction and Theorem 1 -/

/-- Any pair `(h, k) ≠ (0, 0)` can be written as `(m^2 * h₁, m^2 * k₁)` with `m ≠ 0` and
`h₁, k₁` not both divisible by `4`. -/
private theorem extract_four_pow_aux :
    ∀ N : ℕ, ∀ h k : ℤ, h.natAbs + k.natAbs = N → (h ≠ 0 ∨ k ≠ 0) →
      ∃ (m h₁ k₁ : ℤ), m ≠ 0 ∧ h = m ^ 2 * h₁ ∧ k = m ^ 2 * k₁ ∧ ¬(4 ∣ h₁ ∧ 4 ∣ k₁) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro h k hN hne
    by_cases h4 : 4 ∣ h ∧ 4 ∣ k
    · obtain ⟨⟨h', rfl⟩, ⟨k', rfl⟩⟩ := h4
      have hne' : h' ≠ 0 ∨ k' ≠ 0 := by
        rcases hne with h0 | k0
        · left; omega
        · right; omega
      have hlt : h'.natAbs + k'.natAbs < N := by
        have hm_abs : (4 * h').natAbs = 4 * h'.natAbs := Int.natAbs_mul 4 h'
        have hk_abs : (4 * k').natAbs = 4 * k'.natAbs := Int.natAbs_mul 4 k'
        have hpos_sum : 0 < h'.natAbs + k'.natAbs := by
          rcases hne' with h0 | k0
          · exact Nat.add_pos_left (Int.natAbs_pos.mpr h0) _
          · exact Nat.add_pos_right _ (Int.natAbs_pos.mpr k0)
        calc
          h'.natAbs + k'.natAbs < 4 * h'.natAbs + 4 * k'.natAbs := by omega
          _ = N := by rw [← hm_abs, ← hk_abs, hN]
      obtain ⟨m, h₁, k₁, hm, hh', hk', hnot4⟩ := ih _ hlt h' k' rfl hne'
      refine ⟨2 * m, h₁, k₁, mul_ne_zero two_ne_zero hm, ?_, ?_, hnot4⟩
      · rw [hh']; ring
      · rw [hk']; ring
    · exact ⟨1, h, k, one_ne_zero, by ring, by ring, h4⟩

/-- Swap symmetry of the triple `(n, n + h, n + k)` condition. -/
private theorem swap_shifts_infinite {h k : ℤ}
    (H : {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + k) ∧
      IsSumTwoNonzeroSq (n + h)}.Infinite) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  have heq : {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)} =
      {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + k) ∧
        IsSumTwoNonzeroSq (n + h)} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    tauto
  rwa [heq]

/-- **Theorem 1** (`\label{Thmhk}`, Section 2): Given two arbitrary integers `h` and `k`, whether
positive, negative, or zero, there exist infinitely many integers `n` such that `n`, `n + h`, and
`n + k` are all expressible as sums of squares of two nonzero integers. -/
theorem thm1_arbitrary_diffs (h k : ℤ) :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h) ∧
      IsSumTwoNonzeroSq (n + k)}.Infinite := by
  by_cases hzero : h = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    apply set_infinite_of_unbounded_above
    intro B
    let r : ℤ := (B.natAbs : ℤ) + 1
    have hr : 0 < r := by positivity
    have hsq : IsSumTwoNonzeroSq ((3 * r) ^ 2 + (4 * r) ^ 2) :=
      isSumTwoNonzeroSq_of_pos (by positivity) (by positivity) rfl
    refine ⟨(3 * r) ^ 2 + (4 * r) ^ 2, ⟨hsq, by simpa using hsq, by simpa using hsq⟩, ?_⟩
    have : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  · have hne : h ≠ 0 ∨ k ≠ 0 := by tauto
    obtain ⟨m, h₁, k₁, hm, rfl, rfl, hnot4⟩ :=
      extract_four_pow_aux (h.natAbs + k.natAbs) h k rfl hne
    have H1 : {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h₁) ∧
        IsSumTwoNonzeroSq (n + k₁)}.Infinite := by
      have hm1 : h₁ % 4 = 0 ∨ h₁ % 4 = 1 ∨ h₁ % 4 = 2 ∨ h₁ % 4 = 3 := by omega
      have hm2 : k₁ % 4 = 0 ∨ k₁ % 4 = 1 ∨ k₁ % 4 = 2 ∨ k₁ % 4 = 3 := by omega
      rcases hm1 with h0 | h1 | h2 | h3 <;> rcases hm2 with k0 | k1' | k2 | k3
      · exfalso; exact hnot4 ⟨by omega, by omega⟩
      · exact infinitely_many_case2 (by omega) (by omega)
      · exact swap_shifts_infinite (infinitely_many_case3a (by omega) (by omega))
      · exact infinitely_many_case2 (by omega) (by omega)
      · exact swap_shifts_infinite (infinitely_many_case2 (by omega) (by omega))
      · exact infinitely_many_case1 (by omega) (by omega)
      · exact swap_shifts_infinite (infinitely_many_case2 (by omega) (by omega))
      · exact infinitely_many_case1 (by omega) (by omega)
      · exact infinitely_many_case3a (by omega) (by omega)
      · exact infinitely_many_case2 (by omega) (by omega)
      · exact infinitely_many_case3b (by omega) (by omega)
      · exact infinitely_many_case2 (by omega) (by omega)
      · exact swap_shifts_infinite (infinitely_many_case2 (by omega) (by omega))
      · exact infinitely_many_case1 (by omega) (by omega)
      · exact swap_shifts_infinite (infinitely_many_case2 (by omega) (by omega))
      · exact infinitely_many_case1 (by omega) (by omega)
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    apply set_infinite_of_unbounded_above
    intro B
    have hexists : ∃ n₀ ∈ {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h₁) ∧
        IsSumTwoNonzeroSq (n + k₁)}, max B 0 < n₀ := by
      by_contra! hle
      have hsub : {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + h₁) ∧
          IsSumTwoNonzeroSq (n + k₁)} ⊆ (Finset.Icc (0 : ℤ) (max B 0) : Set ℤ) := by
        intro n hn
        simp only [Finset.coe_Icc, Set.mem_Icc]
        refine ⟨?_, hle n hn⟩
        obtain ⟨x, y, _, _, rfl⟩ := hn.1
        positivity
      exact H1 ((Finset.finite_toSet _).subset hsub)
    obtain ⟨n₀, ⟨hn₀, hn₀h, hn₀k⟩, hgt⟩ := hexists
    have hgtB : B < n₀ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hn₀_pos : 0 < n₀ := lt_of_le_of_lt (le_max_right _ _) hgt
    refine ⟨m ^ 2 * n₀, ⟨hn₀.mul_sq hm, ?_, ?_⟩, ?_⟩
    · have : m ^ 2 * n₀ + m ^ 2 * h₁ = m ^ 2 * (n₀ + h₁) := by ring
      rw [this]
      exact hn₀h.mul_sq hm
    · have : m ^ 2 * n₀ + m ^ 2 * k₁ = m ^ 2 * (n₀ + k₁) := by ring
      rw [this]
      exact hn₀k.mul_sq hm
    · nlinarith

end Papers.arxiv_2310_13317

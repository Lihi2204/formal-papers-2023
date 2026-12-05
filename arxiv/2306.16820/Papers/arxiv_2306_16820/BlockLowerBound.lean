module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü,
   Yuhan Zhang, "Correct order on some certain weighted representation functions",
   arXiv:2306.16820, https://arxiv.org/abs/2306.16820, DOI: https://doi.org/10.5802/crmath.573.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.WeightedRepresentation

/-!
# Three-Case Block Lower Bound for Weighted Representation Functions

Quantitative block-decomposition lower bounds and threshold-obstruction theorems for the
`(1, k)`-weighted representation count `Set.weightedRepCount A 1 k n` of balanced partitions
`A ∈ Set.equalWeightedRepSet k` (`k ≥ 2`), formalizing the three-case dilation-block argument of
Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü, and Yuhan Zhang, *Correct order on some certain weighted
representation functions* (`arXiv:2306.16820`, `main.tex`) under
standard Lean axioms:

1. **Odd power threshold (`exists_odd_pow_gt`)**: for `2 ≤ k` and any `T : ℕ`, there exists an odd
   exponent `g : ℕ` with `T < k ^ g`.
2. **Pointwise three-case block lower bound (`pow_sub_five_sub_mod_le_weightedRepCount`)**:
   for any `StrictMono` sequence `u : ℕ → ℕ` with odd multiplicative period `a` (`u (i + a) =
   k * u i`) whose blocks `[u i, u (i + 1))` alternate membership in `A` by parity of `i`, if
   `A` and `Aᶜ` have equal `(1, k)`-representation count at `n` and `n / (k ^ g + 1)` lies in
   `[k ^ s * u ℓ, k ^ s * u (ℓ + 1))` (`ℓ < a`, `8 ≤ s`, `2 * (k ^ g + 1) ≤ k ^ (s - 5)`), then
   `k ^ (s - 5) - n % (k ^ g + 1) ≤ A.weightedRepCount 1 k n`.
3. **Obstructions to `i₀ = 0` dilation and prefix truncation
   (`not_forall_block_mul_of_mem_equalWeightedRepSet`,
   `diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul`,
   `diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul`)**: for `2 ≤ k`, no balanced
   partition `A ∈ Set.equalWeightedRepSet k` with alternating block endpoints `t` can satisfy
   `t (i + a) = k * t i` starting at `i = 0` for odd `a`, nor does truncating `A \ [0, t i₀)` at
   any dilation threshold `i₀` remain in `Set.equalWeightedRepSet k`.
4. **Eventual linear lower bounds (`eventually_weightedRepCount_ge_linear_of_even_block_mul`,
   `eventually_weightedRepCount_ge_linear_of_eventually_block_mul`)**: shifting the block
   index sequence while keeping `A ∈ Set.equalWeightedRepSet k` intact yields explicit eventual
   linear lower bounds `(n : ℝ) / (k ^ 5 * t (i₀ + a) * (k ^ g + 2)) - (k ^ g + 1) ≤
   A.weightedRepCount 1 k n` for `Even i₀` and `(n : ℝ) / (k ^ 5 * t (2 * i₀ + a) * (k ^ g + 2)) -
   (k ^ g + 1) ≤ A.weightedRepCount 1 k n` for arbitrary `i₀`.

## Main declarations

- `Papers.arxiv_2306_16820.exists_odd_pow_gt`: existence of an odd exponent `g` with `T < k ^ g`
  for `2 ≤ k`.
- `Papers.arxiv_2306_16820.pow_sub_five_sub_mod_le_weightedRepCount`: pointwise
  `k ^ (s - 5) - n % (k ^ g + 1)` lower bound across the interior, left-boundary, and
  right-boundary subcases of `[k ^ s * u ℓ, k ^ s * u (ℓ + 1))`.
- `Papers.arxiv_2306_16820.not_forall_block_mul_of_mem_equalWeightedRepSet`: obstruction under
  standard Lean axioms proving that no `A ∈ Set.equalWeightedRepSet k` (`2 ≤ k`) admits
  `∀ i : ℕ, t (i + a) = k * t i` with odd `a`.
- `Papers.arxiv_2306_16820.diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul`,
  `Papers.arxiv_2306_16820.diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul`:
  obstructions under standard Lean axioms proving that
  `A \ Set.Ico 0 (t i₀) ∉ Set.equalWeightedRepSet k` whenever `t (i + a) = k * t i` holds for all
  `i ≥ i₀` with `2 ≤ k` and `Odd a`.
- `Papers.arxiv_2306_16820.eventually_weightedRepCount_ge_linear_of_even_block_mul`: eventual
  explicit linear lower bound on `A.weightedRepCount 1 k n` from `t (i + a) = k * t i` starting at
  an even index `i₀`.
- `Papers.arxiv_2306_16820.eventually_weightedRepCount_ge_linear_of_eventually_block_mul`:
  eventual explicit linear lower bound from `t (i + a) = k * t i` starting at an arbitrary index
  `i₀` (evaluated at the even threshold `2 * i₀`).

## Source correspondence

Corresponds to Section 2 (lines 179–248, proof of Theorem 1.1) of
`main.tex` (`arXiv:2306.16820`):

- Odd power exponent choice (`k ^ g > T`, line 182):
  `Papers.arxiv_2306_16820.exists_odd_pow_gt`.
- Three-case block decomposition estimate `r_{1, k}(A, n) ≥ k ^ (s - 5) - r` (Cases I–III,
  lines 184–247): `Papers.arxiv_2306_16820.pow_sub_five_sub_mod_le_weightedRepCount`.
- Obstruction to the literal `i₀ = 0` and `A \ [0, t_{i₀})` reduction (lines 180–192):
  `Papers.arxiv_2306_16820.not_forall_block_mul_of_mem_equalWeightedRepSet`,
  `Papers.arxiv_2306_16820.diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul`,
  `Papers.arxiv_2306_16820.diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul`.
- Eventual linear bound `r_{1, k}(A, n) ≥ n / (k ^ 5 * t_{i₀ + a} * (k ^ g + 2)) - (k ^ g + 1)`
  via shifted block-index sequences at `Even i₀` and `2 * i₀` (lines 180–248):
  `Papers.arxiv_2306_16820.eventually_weightedRepCount_ge_linear_of_even_block_mul`,
  `Papers.arxiv_2306_16820.eventually_weightedRepCount_ge_linear_of_eventually_block_mul`.

## Formalization notes

As recorded in `README.md#formalization-notes`, `main.tex` lines 180–192 (`arXiv:2306.16820`)
informally reduce a general dilation threshold `i₀` to `i₀ = 0` by passing to `A \ [0, t_{i₀})` in
place of `A`. For `k ≥ 2` and odd `a`, no `A ∈ Ψ_k` satisfies `t (i + a) = k * t i` from `i = 0`
(`not_forall_block_mul_of_mem_equalWeightedRepSet`), and the truncated set `A \ [0, t_{i₀})` does
not belong to `Ψ_k` (`diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul`). Keeping
`A ∈ Ψ_k` unchanged and shifting the block-index sequence to `u j = t (2 * i₀ + j)` yields the
explicit eventual linear lower bounds proved here.
-/

public section

namespace Papers.arxiv_2306_16820

/-- For every integer base `k ≥ 2` and threshold `T : ℕ`, there exists an odd natural number `g`
such that `T < k ^ g`. -/
theorem exists_odd_pow_gt {k : ℕ} (hk : 2 ≤ k) (T : ℕ) :
    ∃ g : ℕ, Odd g ∧ T < k ^ g :=
  ⟨2 * T + 1, ⟨T, rfl⟩, (by omega : T < 2 * T + 1).trans
    ((2 * T + 1).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk _))⟩

section BlockLowerBound

private lemma pow_pred_mul_add_le_pow_mul {k g s D : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g) (hs : 8 ≤ s)
    (hD : 4 * D < k ^ g) :
    k ^ (g - 1) * k ^ (s - 4) + k ^ (s - 1) * D ≤ k ^ (g - 1) * k ^ s := by
  have hrhs : k ^ (g - 1) * k ^ s = k ^ (s - 1) * k ^ g := by
    rw [← pow_add, show g - 1 + s = s - 1 + g by omega, pow_add]
  have h1 : 2 * (k ^ (g - 1) * k ^ (s - 4)) ≤ k ^ (s - 1) * k ^ g := calc
    2 * (k ^ (g - 1) * k ^ (s - 4))
      ≤ k * (k ^ (g - 1) * k ^ (s - 4)) := Nat.mul_le_mul_right _ hk
    _ = k ^ (g + (s - 4)) := by
        rw [← pow_add, ← pow_succ', show g - 1 + (s - 4) + 1 = g + (s - 4) by omega]
    _ ≤ k ^ (s - 1 + g) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = k ^ (s - 1) * k ^ g := pow_add k (s - 1) g
  have h2 : 2 * (k ^ (s - 1) * D) ≤ k ^ (s - 1) * k ^ g := by
    rw [← mul_left_comm]
    exact Nat.mul_le_mul_left (k ^ (s - 1)) (by omega)
  omega

private lemma shift_forward_card_le_weightedRepCount {B : Set ℕ} {k g m r n : ℕ}
    (hk : 2 ≤ k) (hg : 1 ≤ g) (hn : (k ^ g + 1) * m + r = n) {S : Finset ℕ}
    (h1 : ∀ q ∈ S, m + k * q + r ∈ B)
    (h2_le : ∀ q ∈ S, q ≤ k ^ (g - 1) * m)
    (h2 : ∀ q ∈ S, k ^ (g - 1) * m - q ∈ B) :
    S.card ≤ B.weightedRepCount 1 k n := by
  let f : ℕ → ℕ × ℕ := fun q ↦ (m + k * q + r, k ^ (g - 1) * m - q)
  have hinj : Set.InjOn f (S : Set ℕ) := fun q₁ _ q₂ _ h ↦ by
    have hfst : m + k * q₁ + r = m + k * q₂ + r := congrArg Prod.fst h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega)
  refine Set.card_le_weightedRepCount_of_injOn (by omega) hinj fun q hq ↦ ⟨h1 q hq, h2 q hq, ?_⟩
  have hkg : k * (k ^ (g - 1) * m) = k ^ g * m := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hg]
  have hkq_le : k * q ≤ k ^ g * m := hkg ▸ Nat.mul_le_mul_left k (h2_le q hq)
  have hsub : k * (k ^ (g - 1) * m - q) = k ^ g * m - k * q := by rw [Nat.mul_sub, hkg]
  dsimp only [f]
  rw [hsub]
  rw [add_one_mul] at hn
  omega

private lemma case_one_weightedRepCount_ge {B : Set ℕ} {u : ℕ → ℕ} {k g n s p : ℕ}
    (hk : 2 ≤ k) (hg : 1 ≤ g) (hs : 8 ≤ s)
    (hBp : Set.Ico (u p) (u (p + 1)) ⊆ B)
    (hBpg : Set.Ico (k ^ (g - 1) * u p) (k ^ (g - 1) * u (p + 1)) ⊆ B)
    (hm_lo : u p + k ^ (s - 4) ≤ n / (k ^ g + 1))
    (hm_hi : n / (k ^ g + 1) + k ^ (s - 4) ≤ u (p + 1)) :
    k ^ (s - 5) - n % (k ^ g + 1) ≤ B.weightedRepCount 1 k n := by
  have hn_eq := Nat.div_add_mod n (k ^ g + 1)
  set m := n / (k ^ g + 1)
  set r := n % (k ^ g + 1)
  let S := Finset.range (k ^ (s - 5) - r)
  have hks4 : k * k ^ (s - 5) = k ^ (s - 4) := by
    rw [← pow_succ', show s - 5 + 1 = s - 4 by omega]
  have hkg_pos : 0 < k ^ (g - 1) := Nat.pow_pos (by omega)
  have hcard : S.card = k ^ (s - 5) - r := Finset.card_range _
  rw [← hcard]
  refine shift_forward_card_le_weightedRepCount hk hg hn_eq ?_ ?_ ?_
  · intro q hq
    have hq_lt : q < k ^ (s - 5) - r := Finset.mem_range.mp hq
    have hqr : k * (q + r + 1) ≤ k ^ (s - 4) := hks4 ▸ Nat.mul_le_mul_left k (by omega)
    have hr_le : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
    have hmul_expand : k * (q + r + 1) = k * q + k * r + k := by ring
    exact hBp ⟨by omega, by omega⟩
  · intro q hq
    have hq_lt : q < k ^ (s - 4) :=
      (Finset.mem_range.mp hq).trans_le ((Nat.sub_le _ _).trans
        (hks4 ▸ Nat.le_mul_of_pos_left _ (by omega)))
    have h1 : k ^ (s - 4) ≤ k ^ (g - 1) * k ^ (s - 4) := Nat.le_mul_of_pos_left _ hkg_pos
    have h2 : k ^ (g - 1) * (u p + k ^ (s - 4)) ≤ k ^ (g - 1) * m :=
      Nat.mul_le_mul_left _ hm_lo
    rw [mul_add] at h2
    omega
  · intro q hq
    have hq_lt : q < k ^ (s - 4) :=
      (Finset.mem_range.mp hq).trans_le ((Nat.sub_le _ _).trans
        (hks4 ▸ Nat.le_mul_of_pos_left _ (by omega)))
    have h1 : k ^ (s - 4) ≤ k ^ (g - 1) * k ^ (s - 4) := Nat.le_mul_of_pos_left _ hkg_pos
    have h2 : k ^ (g - 1) * (u p + k ^ (s - 4)) ≤ k ^ (g - 1) * m :=
      Nat.mul_le_mul_left _ hm_lo
    have h3 : k ^ (g - 1) * m < k ^ (g - 1) * u (p + 1) :=
      Nat.mul_lt_mul_of_pos_left
        (by have := Nat.pow_pos (a := k) (n := s - 4) (by omega); omega) hkg_pos
    rw [mul_add] at h2
    exact hBpg ⟨by omega, by omega⟩

private lemma case_two_weightedRepCount_ge {B : Set ℕ} {u : ℕ → ℕ} {k a g n s ℓ : ℕ}
    (hk : 2 ≤ k) (hu : StrictMono u) (ha : 1 ≤ a)
    (hshift : ∀ i : ℕ, u (i + a) = k * u i)
    (hg : 1 ≤ g) (hT : 4 * (u (a + 2) - u 0) < k ^ g)
    (hℓ : ℓ < a) (hs : 8 ≤ s)
    (hBpm2 : Set.Ico (u (ℓ + s * a - 2)) (u (ℓ + s * a - 1)) ⊆ B)
    (hBpg : Set.Ico (k ^ (g - 1) * u (ℓ + s * a)) (k ^ (g - 1) * u (ℓ + s * a + 1)) ⊆ B)
    (hm_lo : u (ℓ + s * a) ≤ n / (k ^ g + 1))
    (hm_hi : n / (k ^ g + 1) < u (ℓ + s * a) + k ^ (s - 4)) :
    k ^ (s - 5) - n % (k ^ g + 1) ≤ B.weightedRepCount 1 k n := by
  have hn_eq := Nat.div_add_mod n (k ^ g + 1)
  set p := ℓ + s * a
  set m := n / (k ^ g + 1)
  set r := n % (k ^ g + 1)
  have hu_pow : ∀ c i : ℕ, u (i + c * a) = k ^ c * u i := fun c i ↦
    Set.block_add_mul_eq_pow_mul (i₀ := 0) (fun idx _ ↦ hshift idx) c (Nat.zero_le i)
  have hsa1 : 1 * a + (s - 1) * a = s * a := by rw [← add_mul, show 1 + (s - 1) = s by omega]
  have hsa3 : 3 * a + (s - 3) * a = s * a := by rw [← add_mul, show 3 + (s - 3) = s by omega]
  have hp_ge : a + 2 ≤ p := by
    have := Nat.mul_le_mul_left 8 ha; have := Nat.mul_le_mul_right a hs; omega
  set V₀ := u (p - a)
  set V₁ := u (p - 1 - a)
  set V₂ := u (p - 2 - a)
  have hV_ord : V₂ < V₁ ∧ V₁ < V₀ := ⟨hu (by omega), hu (by omega)⟩
  have hkV₀ : k * V₀ = u p := by
    simpa [V₀, show p - a + a = p by omega] using (hshift (p - a)).symm
  have hkV₁ : k * V₁ = u (p - 1) := by
    simpa [V₁, show p - 1 - a + a = p - 1 by omega] using (hshift (p - 1 - a)).symm
  have hkV₂ : k * V₂ = u (p - 2) := by
    simpa [V₂, show p - 2 - a + a = p - 2 by omega] using (hshift (p - 2 - a)).symm
  have hV₁_sub_V₂ : 4 * k ^ (s - 5) ≤ V₁ - V₂ := by
    set j := ℓ + 2 * a - 2
    have hj₂ : V₂ = k ^ (s - 3) * u j := by
      dsimp only [V₂]
      rw [show p - 2 - a = j + (s - 3) * a by omega]
      exact hu_pow (s - 3) j
    have hj₁ : V₁ = k ^ (s - 3) * u (j + 1) := by
      dsimp only [V₁]
      rw [show p - 1 - a = (j + 1) + (s - 3) * a by omega]
      exact hu_pow (s - 3) (j + 1)
    have huj : 1 ≤ u (j + 1) - u j := by have := hu (by omega : j < j + 1); omega
    have hks3 : 4 * k ^ (s - 5) ≤ k ^ (s - 3) := calc
      4 * k ^ (s - 5) ≤ k ^ 2 * k ^ (s - 5) :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hk 2)
      _ = k ^ (s - 3) := by rw [← pow_add, show 2 + (s - 5) = s - 3 by omega]
    calc 4 * k ^ (s - 5) ≤ k ^ (s - 3) * 1 := by omega
      _ ≤ k ^ (s - 3) * (u (j + 1) - u j) := Nat.mul_le_mul_left _ huj
      _ = V₁ - V₂ := by rw [hj₁, hj₂, ← Nat.mul_sub]
  have hV₀_sub_V₂ : V₀ - V₂ ≤ k ^ (s - 1) * (u (a + 2) - u 0) := by
    have hV₀_eq : V₀ = k ^ (s - 1) * u ℓ := by
      dsimp only [V₀]
      rw [show p - a = ℓ + (s - 1) * a by omega]
      exact hu_pow (s - 1) ℓ
    by_cases hℓ2 : 2 ≤ ℓ
    · have hV₂_eq : V₂ = k ^ (s - 1) * u (ℓ - 2) := by
        dsimp only [V₂]
        rw [show p - 2 - a = (ℓ - 2) + (s - 1) * a by omega]
        exact hu_pow (s - 1) (ℓ - 2)
      have hu_lo : u 0 ≤ u (ℓ - 2) := hu.monotone (Nat.zero_le _)
      have hu_hi : u ℓ ≤ u (a + 2) := hu.monotone (by omega)
      rw [hV₀_eq, hV₂_eq, ← Nat.mul_sub]
      exact Nat.mul_le_mul_left _ (by omega)
    · have hu_lt : u (ℓ + a) < u (a + 2) := hu (by omega)
      rw [hshift ℓ] at hu_lt
      have h2u : 2 * u ℓ ≤ k * u ℓ := Nat.mul_le_mul_right _ hk
      have hu0 : u 0 ≤ u ℓ := hu.monotone (Nat.zero_le _)
      exact (Nat.sub_le V₀ V₂).trans (hV₀_eq ▸ Nat.mul_le_mul_left _ (by omega))
  let S := Finset.Ioc (V₀ - V₁ + k ^ (s - 5) + r) (V₀ - V₂)
  let f : ℕ → ℕ × ℕ := fun q ↦ (m - k * q + r, k ^ (g - 1) * m + q)
  have hinj : Set.InjOn f (S : Set ℕ) := fun q₁ _ q₂ _ h ↦ by
    have hsnd : k ^ (g - 1) * m + q₁ = k ^ (g - 1) * m + q₂ := congrArg Prod.snd h
    omega
  have hcard_ge : k ^ (s - 5) - r ≤ S.card := by
    rw [Nat.card_Ioc]
    omega
  refine hcard_ge.trans (Set.card_le_weightedRepCount_of_injOn (by omega) hinj fun q hq ↦ ?_)
  obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp hq
  have hkq_le_m : k * q + u (p - 2) ≤ m := by
    have h1 : k * q + k * V₂ ≤ k * V₀ := by
      have := Nat.mul_le_mul_left k hq_hi
      rw [Nat.mul_sub] at this
      have := Nat.mul_le_mul_left k hV_ord.1.le
      have := Nat.mul_le_mul_left k hV_ord.2.le
      omega
    rw [hkV₂, hkV₀] at h1
    exact h1.trans hm_lo
  have hks4 : k * k ^ (s - 5) = k ^ (s - 4) := by
    rw [← pow_succ', show s - 5 + 1 = s - 4 by omega]
  have h1_hi : m - k * q + r < u (p - 1) := by
    have hmul : k * (V₀ - V₁ + k ^ (s - 5) + r + 1) ≤ k * q := Nat.mul_le_mul_left k hq_lo
    have hsub : k * (V₀ - V₁) = u p - u (p - 1) := by rw [Nat.mul_sub, hkV₀, hkV₁]
    have hup_ord : u (p - 1) ≤ u p := hu.monotone (by omega)
    have hr_le : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
    have hexp : k * (V₀ - V₁ + k ^ (s - 5) + r + 1) =
        k * (V₀ - V₁) + k * k ^ (s - 5) + k * r + k := by ring
    rw [hexp, hsub, hks4] at hmul
    omega
  have hup_gap : u p + k ^ s ≤ u (p + 1) := by
    have hp0 : u p = k ^ s * u ℓ := hu_pow s ℓ
    have hp1 : u (p + 1) = k ^ s * u (ℓ + 1) := by
      rw [show p + 1 = (ℓ + 1) + s * a by omega]
      exact hu_pow s (ℓ + 1)
    have huℓ : u ℓ + 1 ≤ u (ℓ + 1) := hu (by omega : ℓ < ℓ + 1)
    calc u p + k ^ s = k ^ s * (u ℓ + 1) := by rw [hp0, mul_add, mul_one]
      _ ≤ k ^ s * u (ℓ + 1) := Nat.mul_le_mul_left _ huℓ
      _ = u (p + 1) := hp1.symm
  have h2_hi : k ^ (g - 1) * m + q < k ^ (g - 1) * u (p + 1) := by
    have hm_mul : k ^ (g - 1) * m < k ^ (g - 1) * u p + k ^ (g - 1) * k ^ (s - 4) := by
      rw [← mul_add]
      exact Nat.mul_lt_mul_of_pos_left hm_hi (Nat.pow_pos (by omega))
    have hpow_le := pow_pred_mul_add_le_pow_mul hk hg hs hT
    have hgap_mul : k ^ (g - 1) * u p + k ^ (g - 1) * k ^ s ≤ k ^ (g - 1) * u (p + 1) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hup_gap
    have hq_bound : q ≤ k ^ (s - 1) * (u (a + 2) - u 0) := hq_hi.trans hV₀_sub_V₂
    omega
  have h2_lo : k ^ (g - 1) * u p ≤ k ^ (g - 1) * m + q :=
    (Nat.mul_le_mul_left _ hm_lo).trans (Nat.le_add_right _ _)
  have hsum : (m - k * q + r) + k * (k ^ (g - 1) * m + q) = n := by
    have hkg : k * (k ^ (g - 1) * m) = k ^ g * m := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hg]
    rw [add_one_mul] at hn_eq
    rw [mul_add, hkg]
    omega
  dsimp only [f]
  exact ⟨hBpm2 ⟨by omega, h1_hi⟩, hBpg ⟨h2_lo, h2_hi⟩, hsum⟩

private lemma case_three_weightedRepCount_ge {B : Set ℕ} {u : ℕ → ℕ} {k a g n s ℓ : ℕ}
    (hk : 2 ≤ k) (hu : StrictMono u)
    (hshift : ∀ i : ℕ, u (i + a) = k * u i)
    (hg : 1 ≤ g) (hT : 4 * (u (a + 2) - u 0) < k ^ g)
    (hℓ : ℓ < a) (hs : 8 ≤ s) (hsg : 2 * (k ^ g + 1) ≤ k ^ (s - 5))
    (hBpp2 : Set.Ico (u (ℓ + s * a + 2)) (u (ℓ + s * a + 3)) ⊆ B)
    (hBpg : Set.Ico (k ^ (g - 1) * u (ℓ + s * a)) (k ^ (g - 1) * u (ℓ + s * a + 1)) ⊆ B)
    (hm_hi : n / (k ^ g + 1) < u (ℓ + s * a + 1))
    (hm_near : u (ℓ + s * a + 1) < n / (k ^ g + 1) + k ^ (s - 4)) :
    k ^ (s - 5) - n % (k ^ g + 1) ≤ B.weightedRepCount 1 k n := by
  have hn_eq := Nat.div_add_mod n (k ^ g + 1)
  set p := ℓ + s * a
  set m := n / (k ^ g + 1)
  set r := n % (k ^ g + 1)
  have hu_pow : ∀ c i : ℕ, u (i + c * a) = k ^ c * u i := fun c i ↦
    Set.block_add_mul_eq_pow_mul (i₀ := 0) (fun idx _ ↦ hshift idx) c (Nat.zero_le i)
  have hks1_pos : 0 < k ^ (s - 1) := Nat.pow_pos (by omega)
  have hks : k * k ^ (s - 1) = k ^ s := by rw [← pow_succ', show s - 1 + 1 = s by omega]
  set W₁ := k ^ (s - 1) * u (ℓ + 1)
  set W₂ := k ^ (s - 1) * u (ℓ + 2)
  set W₃ := k ^ (s - 1) * u (ℓ + 3)
  have hW_ord : W₁ < W₂ ∧ W₂ < W₃ :=
    ⟨Nat.mul_lt_mul_of_pos_left (hu (by omega : ℓ + 1 < ℓ + 2)) hks1_pos,
      Nat.mul_lt_mul_of_pos_left (hu (by omega : ℓ + 2 < ℓ + 3)) hks1_pos⟩
  have hkW₁ : k * W₁ = u (p + 1) := by
    rw [show k * W₁ = k ^ s * u (ℓ + 1) by rw [← mul_assoc, hks], ← hu_pow s (ℓ + 1)]
    congr 1; omega
  have hkW₂ : k * W₂ = u (p + 2) := by
    rw [show k * W₂ = k ^ s * u (ℓ + 2) by rw [← mul_assoc, hks], ← hu_pow s (ℓ + 2)]
    congr 1; omega
  have hkW₃ : k * W₃ = u (p + 3) := by
    rw [show k * W₃ = k ^ s * u (ℓ + 3) by rw [← mul_assoc, hks], ← hu_pow s (ℓ + 3)]
    congr 1; omega
  have hW₃_sub_W₂ : 16 * k ^ (s - 5) ≤ W₃ - W₂ := by
    have hu_diff : 1 ≤ u (ℓ + 3) - u (ℓ + 2) := by
      have := hu (by omega : ℓ + 2 < ℓ + 3); omega
    have hks1 : 16 * k ^ (s - 5) ≤ k ^ (s - 1) := calc
      16 * k ^ (s - 5) ≤ k ^ 4 * k ^ (s - 5) :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hk 4)
      _ = k ^ (s - 1) := by rw [← pow_add, show 4 + (s - 5) = s - 1 by omega]
    calc 16 * k ^ (s - 5) ≤ k ^ (s - 1) * 1 := by omega
      _ ≤ k ^ (s - 1) * (u (ℓ + 3) - u (ℓ + 2)) := Nat.mul_le_mul_left _ hu_diff
      _ = W₃ - W₂ := by rw [← Nat.mul_sub]
  have hW₃_sub_W₁ : W₃ - W₁ ≤ k ^ (s - 1) * (u (a + 2) - u 0) := by
    have hu0 : u 0 ≤ u (ℓ + 1) := hu.monotone (Nat.zero_le _)
    have hua : u (ℓ + 3) ≤ u (a + 2) := hu.monotone (by omega)
    rw [← Nat.mul_sub]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr_lt : r < k ^ g + 1 := Nat.mod_lt n (by omega)
  let S := Finset.Icc (W₂ - W₁ + k ^ (s - 5)) (W₃ - W₁ - r)
  have hcard_ge : k ^ (s - 5) - r ≤ S.card := by
    rw [Nat.card_Icc]
    omega
  have hup_gap : u p + k ^ s ≤ u (p + 1) := by
    have hp0 : u p = k ^ s * u ℓ := hu_pow s ℓ
    have hp1 : u (p + 1) = k ^ s * u (ℓ + 1) := by
      rw [show p + 1 = (ℓ + 1) + s * a by omega]
      exact hu_pow s (ℓ + 1)
    have huℓ : u ℓ + 1 ≤ u (ℓ + 1) := hu (by omega : ℓ < ℓ + 1)
    calc u p + k ^ s = k ^ s * (u ℓ + 1) := by rw [hp0, mul_add, mul_one]
      _ ≤ k ^ s * u (ℓ + 1) := Nat.mul_le_mul_left _ huℓ
      _ = u (p + 1) := hp1.symm
  have hgap_mul : k ^ (g - 1) * u p + k ^ (g - 1) * k ^ s ≤
      k ^ (g - 1) * m + k ^ (g - 1) * k ^ (s - 4) := by
    simpa only [mul_add] using Nat.mul_le_mul_left (k ^ (g - 1)) (hup_gap.trans hm_near.le)
  have hpow_le := pow_pred_mul_add_le_pow_mul hk hg hs hT
  refine hcard_ge.trans (shift_forward_card_le_weightedRepCount hk hg hn_eq ?_ ?_ ?_)
  · intro q hq
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Icc.mp hq
    have hks4 : k * k ^ (s - 5) = k ^ (s - 4) := by
      rw [← pow_succ', show s - 5 + 1 = s - 4 by omega]
    have hlo_mul : k * (W₂ - W₁ + k ^ (s - 5)) ≤ k * q := Nat.mul_le_mul_left k hq_lo
    rw [mul_add, Nat.mul_sub, hkW₂, hkW₁, hks4] at hlo_mul
    have hup12 : u (p + 1) ≤ u (p + 2) := hu.monotone (by omega)
    have hqr_le : q + r ≤ W₃ - W₁ := by omega
    have hhi_mul : k * (q + r) ≤ k * (W₃ - W₁) := Nat.mul_le_mul_left k hqr_le
    rw [mul_add, Nat.mul_sub, hkW₃, hkW₁] at hhi_mul
    have hup13 : u (p + 1) ≤ u (p + 3) := hu.monotone (by omega)
    have hr_le : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
    exact hBpp2 ⟨by omega, by omega⟩
  · intro q hq
    obtain ⟨_, hq_hi⟩ := Finset.mem_Icc.mp hq
    have hq_bound : q ≤ k ^ (s - 1) * (u (a + 2) - u 0) :=
      (hq_hi.trans (Nat.sub_le _ _)).trans hW₃_sub_W₁
    omega
  · intro q hq
    obtain ⟨_, hq_hi⟩ := Finset.mem_Icc.mp hq
    have hq_bound : q ≤ k ^ (s - 1) * (u (a + 2) - u 0) :=
      (hq_hi.trans (Nat.sub_le _ _)).trans hW₃_sub_W₁
    have hm_lt : k ^ (g - 1) * m < k ^ (g - 1) * u (p + 1) :=
      Nat.mul_lt_mul_of_pos_left hm_hi (Nat.pow_pos (by omega))
    exact hBpg ⟨by omega, by omega⟩

/-- **Pointwise three-case block lower bound**: let `k ≥ 2`, `u : ℕ → ℕ` be strictly increasing
with odd multiplicative shift period `a` (`u (i + a) = k * u i`) and parity-alternating block
membership `x ∈ A ↔ Even i` on each `[u i, u (i + 1))`, and `g` be an odd exponent with
`4 * (u (a + 2) - u 0) < k ^ g`. Whenever `A` and `Aᶜ` have equal `(1, k)`-representation counts at
`n` and `n / (k ^ g + 1) ∈ [k ^ s * u ℓ, k ^ s * u (ℓ + 1))` with `ℓ < a`, `8 ≤ s`, and
`2 * (k ^ g + 1) ≤ k ^ (s - 5)`, one has `k ^ (s - 5) - n % (k ^ g + 1) ≤ A.weightedRepCount 1 k n`.
-/
theorem pow_sub_five_sub_mod_le_weightedRepCount {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    {u : ℕ → ℕ} (hu : StrictMono u) {a : ℕ} (ha : Odd a)
    (hshift : ∀ i : ℕ, u (i + a) = k * u i)
    (hmem : ∀ i x : ℕ, x ∈ Set.Ico (u i) (u (i + 1)) → (x ∈ A ↔ Even i))
    {g : ℕ} (hg : Odd g) (hT : 4 * (u (a + 2) - u 0) < k ^ g)
    {n s ℓ : ℕ} (hbal : A.weightedRepCount 1 k n = Aᶜ.weightedRepCount 1 k n)
    (hℓ : ℓ < a) (hs : 8 ≤ s) (hsg : 2 * (k ^ g + 1) ≤ k ^ (s - 5))
    (hm : n / (k ^ g + 1) ∈ Set.Ico (k ^ s * u ℓ) (k ^ s * u (ℓ + 1))) :
    k ^ (s - 5) - n % (k ^ g + 1) ≤ A.weightedRepCount 1 k n := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨g', hg'⟩ := hg
  have ha1 : 1 ≤ a := by omega
  have hg1 : 1 ≤ g := by omega
  have hu_pow : ∀ c i : ℕ, u (i + c * a) = k ^ c * u i := fun c i ↦
    Set.block_add_mul_eq_pow_mul (i₀ := 0) (fun idx _ ↦ hshift idx) c (Nat.zero_le i)
  let p := ℓ + s * a
  have hp_ge : 8 ≤ p := by
    have := Nat.mul_le_mul_left 8 ha1; have := Nat.mul_le_mul_right a hs; omega
  have hup : u p = k ^ s * u ℓ := hu_pow s ℓ
  have hup1 : u (p + 1) = k ^ s * u (ℓ + 1) := by
    simpa [p, show ℓ + 1 + s * a = ℓ + s * a + 1 by omega] using hu_pow s (ℓ + 1)
  let B : Set ℕ := if Even p then A else Aᶜ
  have hAB : A.weightedRepCount 1 k n = B.weightedRepCount 1 k n := by
    by_cases hp : Even p <;> simp [B, hp, hbal]
  have hB_sub : ∀ q : ℕ, (Even q ↔ Even p) → Set.Ico (u q) (u (q + 1)) ⊆ B := fun q hqp x hx ↦ by
    have hxA := hmem q x hx
    by_cases hp : Even p <;> simp [B, hp, hxA, hqp]
  have hBp : Set.Ico (u p) (u (p + 1)) ⊆ B := hB_sub p Iff.rfl
  have hBpm2 : Set.Ico (u (p - 2)) (u (p - 1)) ⊆ B := by
    have hev : Even (p - 2) ↔ Even p := by
      conv_rhs => rw [show p = (p - 2) + 2 by omega]
      simp [Nat.even_add]
    simpa [show p - 2 + 1 = p - 1 by omega] using hB_sub (p - 2) hev
  have hBpp2 : Set.Ico (u (p + 2)) (u (p + 3)) ⊆ B :=
    hB_sub (p + 2) (by simp [Nat.even_add])
  have hBpg : Set.Ico (k ^ (g - 1) * u p) (k ^ (g - 1) * u (p + 1)) ⊆ B := by
    have hev_g : Even ((g - 1) * a) := ⟨g' * a, by rw [show g - 1 = 2 * g' by omega]; ring⟩
    have hsub := hB_sub (p + (g - 1) * a) (by simp [Nat.even_add, hev_g])
    rwa [hu_pow (g - 1) p, show p + (g - 1) * a + 1 = (p + 1) + (g - 1) * a by omega,
      hu_pow (g - 1) (p + 1)] at hsub
  obtain ⟨hm_lo, hm_hi⟩ := hm
  rw [← hup] at hm_lo
  rw [← hup1] at hm_hi
  rw [hAB]
  by_cases hII : n / (k ^ g + 1) < u p + k ^ (s - 4)
  · exact case_two_weightedRepCount_ge hk hu ha1 hshift hg1 hT hℓ hs hBpm2 hBpg hm_lo hII
  · by_cases hIII : u (p + 1) < n / (k ^ g + 1) + k ^ (s - 4)
    · exact case_three_weightedRepCount_ge hk hu hshift hg1 hT hℓ hs hsg hBpp2 hBpg hm_hi hIII
    · exact case_one_weightedRepCount_ge hk hg1 hs hBp hBpg (by omega) (by omega)

/-- **Eventual explicit linear lower bound (even threshold `i₀`)**: if `k ≥ 2`, `A ∈ Ψ_k` has
alternating half-open block decomposition `A = ⋃ i, [t (2 * i), t (2 * i + 1))` with `StrictMono t`,
`a` is odd, `i₀` is even, `t (i + a) = k * t i` for all `i ≥ i₀`, and `g` is odd with
`4 * (t (i₀ + a + 2) - t i₀) < k ^ g`, then eventually
`(n : ℝ) / (k ^ 5 * t (i₀ + a) * (k ^ g + 2)) - (k ^ g + 1) ≤ A.weightedRepCount 1 k n`. -/
theorem eventually_weightedRepCount_ge_linear_of_even_block_mul {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {a i₀ : ℕ} (ha : Odd a)
    (hi₀ : Even i₀) (hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i)
    {g : ℕ} (hg : Odd g) (hT : 4 * (t (i₀ + a + 2) - t i₀) < k ^ g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / ((k ^ 5 * t (i₀ + a) * (k ^ g + 2) : ℕ) : ℝ) - ((k ^ g + 1 : ℕ) : ℝ) ≤
        (A.weightedRepCount 1 k n : ℝ) := by
  let u : ℕ → ℕ := fun i ↦ t (i₀ + i)
  have hu : StrictMono u := fun i j hij ↦ ht (by omega)
  have hu_shift : ∀ i : ℕ, u (i + a) = k * u i := fun i ↦ by
    simpa [u, Nat.add_assoc] using hshift (i₀ + i) (Nat.le_add_right i₀ i)
  have hu_mem : ∀ i x : ℕ, x ∈ Set.Ico (u i) (u (i + 1)) → (x ∈ A ↔ Even i) := fun i x hx ↦ by
    have hx' : x ∈ Set.Ico (t (i₀ + i)) (t (i₀ + i + 1)) :=
      by simpa [u, Nat.add_assoc] using hx
    rw [Set.mem_iff_even_of_mem_block_Ico ht hAt hx', Nat.even_add]
    simp [hi₀]
  have hu_T : 4 * (u (a + 2) - u 0) < k ^ g := by
    simpa [u, show i₀ + (a + 2) = i₀ + a + 2 by omega] using hT
  have hu_pow : ∀ c i : ℕ, u (i + c * a) = k ^ c * u i := fun c i ↦
    Set.block_add_mul_eq_pow_mul (i₀ := 0) (fun idx _ ↦ hu_shift idx) c (Nat.zero_le i)
  obtain ⟨a', ha'⟩ := ha
  have ha_pos : 0 < a := by omega
  have hua_pos : 0 < u a := (Nat.zero_le (u 0)).trans_lt (hu ha_pos)
  obtain ⟨N₀, hN₀⟩ := Set.isBalancedWeightedRep_iff.mp (Set.mem_equalWeightedRepSet_iff.mp hA)
  let s₀ : ℕ := 2 * (k ^ g + 1) + 8
  let N₁ : ℕ := u (s₀ * a) * (k ^ g + 1)
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn₁ : N₁ ≤ n := le_of_max_le_right hn
  have hn_eq := Nat.div_add_mod n (k ^ g + 1)
  have hr_lt : n % (k ^ g + 1) < k ^ g + 1 := Nat.mod_lt n (by positivity)
  set m := n / (k ^ g + 1)
  set r := n % (k ^ g + 1)
  have hm_ge : u (s₀ * a) ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr hn₁
  obtain ⟨q, hq_lo, hq_hi⟩ :=
    Set.exists_mem_block_Ico_of_le hu ((hu.monotone (Nat.zero_le _)).trans hm_ge)
  have hq_div := Nat.div_add_mod q a
  have hℓ : q % a < a := Nat.mod_lt q ha_pos
  set s := q / a
  set ℓ := q % a
  have hq_eq : q = ℓ + s * a := by rw [mul_comm] at hq_div; omega
  have hs₀_le : s₀ ≤ s := by
    have hlt : s₀ * a < q + 1 := hu.lt_iff_lt.mp (hm_ge.trans_lt hq_hi)
    by_contra hlt_s
    have hle_s : (s + 1) * a ≤ s₀ * a := Nat.mul_le_mul_right a (by omega)
    rw [add_one_mul] at hle_s
    omega
  have hs : 8 ≤ s := by omega
  have hsg : 2 * (k ^ g + 1) ≤ k ^ (s - 5) :=
    (by omega : 2 * (k ^ g + 1) ≤ s - 5).trans
      ((s - 5).lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk _))
  have hm_mem : m ∈ Set.Ico (k ^ s * u ℓ) (k ^ s * u (ℓ + 1)) := by
    rw [← hu_pow s ℓ, ← hu_pow s (ℓ + 1), ← hq_eq,
      show ℓ + 1 + s * a = q + 1 by omega]
    exact ⟨hq_lo, hq_hi⟩
  have hcount : k ^ (s - 5) - r ≤ A.weightedRepCount 1 k n :=
    pow_sub_five_sub_mod_le_weightedRepCount hk hu ⟨a', ha'⟩ hu_shift hu_mem hg hu_T
      (hN₀ n hn₀) hℓ hs hsg hm_mem
  have hr_le_pow : r ≤ k ^ (s - 5) := by omega
  have hm_lt_ua : m + 1 ≤ k ^ s * u a :=
    hm_mem.2.trans_le (Nat.mul_le_mul_left (k ^ s) (hu.monotone (by omega : ℓ + 1 ≤ a)))
  have hn_le : n ≤ k ^ (s - 5) * (k ^ 5 * t (i₀ + a) * (k ^ g + 2)) := by
    have hn_lt : n ≤ (k ^ g + 1) * (m + 1) := by rw [mul_add_one]; omega
    have hmul1 : (k ^ g + 1) * (m + 1) ≤ (k ^ g + 2) * (k ^ s * u a) :=
      Nat.mul_le_mul (by omega) hm_lt_ua
    have hks5 : k ^ (s - 5) * k ^ 5 = k ^ s := by
      rw [← pow_add, show s - 5 + 5 = s by omega]
    calc n ≤ (k ^ g + 2) * (k ^ s * u a) := hn_lt.trans hmul1
      _ = k ^ (s - 5) * (k ^ 5 * t (i₀ + a) * (k ^ g + 2)) := by
          dsimp only [u]; rw [← hks5]; ring
  let D : ℕ := k ^ 5 * t (i₀ + a) * (k ^ g + 2)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have hk5 : 0 < k ^ 5 := Nat.pow_pos (by omega)
    have : 0 < D := Nat.mul_pos (Nat.mul_pos hk5 hua_pos) (by positivity)
    exact_mod_cast this
  have hdiv_le : (n : ℝ) / (D : ℝ) ≤ ((k ^ (s - 5) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hD_pos]
    exact_mod_cast hn_le
  have hcast_count : ((k ^ (s - 5) : ℕ) : ℝ) - (r : ℝ) ≤ (A.weightedRepCount 1 k n : ℝ) := by
    rw [← Nat.cast_sub hr_le_pow]
    exact_mod_cast hcount
  have hr_cast : (r : ℝ) ≤ ((k ^ g + 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt.le
  linarith

/-- **Zero-offset dilation obstruction**: for `k ≥ 2`, if `A ∈ Set.equalWeightedRepSet k` has
alternating half-open block decomposition `A = ⋃ i, [t (2 * i), t (2 * i + 1))` with `StrictMono t`
and `a : ℕ` is odd, then `t (i + a) = k * t i` cannot hold for every `i : ℕ`. -/
theorem not_forall_block_mul_of_mem_equalWeightedRepSet {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {a : ℕ} (ha : Odd a) :
    ¬ ∀ i : ℕ, t (i + a) = k * t i := fun hshift ↦ by
  have ha_pos : 0 < a := Odd.pos ha
  have ht0_pos : 1 ≤ t 0 := by
    by_contra h0
    have ht0_eq : t 0 = 0 := by omega
    have hta : t a = 0 := by rw [← zero_add a, hshift 0, ht0_eq, mul_zero]
    exact absurd (ht ha_pos) (by omega)
  have hk1 : 1 ≤ k := by omega
  let D : ℕ → ℤ := fun n ↦
    2 * ((A.weightedRepCount 1 k n : ℤ) - (Aᶜ.weightedRepCount 1 k n : ℤ))
  have hD_step : ∀ m : ℕ, t 0 ≤ m → D (k * m) = D (k * (m - 1)) := fun m hm ↦ by
    have hm1 : 1 ≤ m := ht0_pos.trans hm
    have htel := Set.two_mul_weightedRepCount_sub_compl_sub_prev A hk1
      (Nat.le_mul_of_pos_right k hm1)
    have hsub_km : k * m - k = k * (m - 1) := by rw [Nat.mul_sub, mul_one]
    obtain ⟨idx, hidx⟩ := Set.exists_mem_block_Ico_of_le ht hm
    have hkm_mem : k * m ∈ Set.Ico (t (idx + a)) (t (idx + a + 1)) := by
      rw [hshift idx, show idx + a + 1 = (idx + 1) + a by omega, hshift (idx + 1)]
      exact ⟨Nat.mul_le_mul_left k hidx.1,
        Nat.mul_lt_mul_of_pos_left hidx.2 (by omega)⟩
    have hm_iff := Set.mem_iff_even_of_mem_block_Ico ht hAt hidx
    have hkm_iff := Set.mem_iff_even_of_mem_block_Ico ht hAt hkm_mem
    obtain ⟨r, rfl⟩ := ha
    have hflip : k * m ∈ A ↔ m ∉ A := by
      rw [hkm_iff, hm_iff, ← add_assoc, Nat.even_add_one, Nat.even_add]
      simp
    have hsum0 : A.memSign (k * m) + A.memSign m = 0 := Set.memSign_add_eq_zero_iff.mpr hflip
    rw [Nat.mul_div_right m (by omega : 0 < k), hsub_km, hsum0] at htel
    dsimp only [D]
    linarith
  have hD_const : ∀ s : ℕ, D (k * (t 0 - 1 + s)) = D (k * (t 0 - 1)) := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := hD_step (t 0 - 1 + (s + 1)) (by omega)
      rw [show t 0 - 1 + (s + 1) - 1 = t 0 - 1 + s by omega] at h1
      exact h1.trans ih
  have hD0_neg : D (k * (t 0 - 1)) ≤ -2 := by
    let q := t 0 - 1
    change D (k * q) ≤ -2
    dsimp only [D]
    rw [Set.two_mul_weightedRepCount_sub_compl A hk1 (k * q),
      Nat.mul_div_right q (by omega : 0 < k),
      Finset.sum_range_succ]
    have hq_lt : q < t 0 := by omega
    have hlast : A.memSign (k * q - k * q) + A.memSign q = -2 := by
      rw [Nat.sub_self, Set.memSign_of_notMem (Set.notMem_of_lt_block_zero ht hAt ht0_pos),
        Set.memSign_of_notMem (Set.notMem_of_lt_block_zero ht hAt hq_lt)]
      norm_num
    have hrest : ∑ x ∈ Finset.range q, (A.memSign (k * q - k * x) + A.memSign x) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx ↦ ?_
      have hx_lt : x < t 0 := (Finset.mem_range.mp hx).trans hq_lt
      rw [Set.memSign_of_notMem (Set.notMem_of_lt_block_zero ht hAt hx_lt)]
      rcases Set.memSign_eq_one_or_neg_one A (k * q - k * x) with h | h <;> omega
    linarith
  obtain ⟨N, hN⟩ := Set.isBalancedWeightedRep_iff.mp (Set.mem_equalWeightedRepSet_iff.mp hA)
  have hDN : D (k * (t 0 - 1 + N)) = 0 := by
    dsimp only [D]
    have hge : N ≤ k * (t 0 - 1 + N) := by
      have hmul := Nat.le_mul_of_pos_left (t 0 - 1 + N) hk1
      omega
    rw [hN (k * (t 0 - 1 + N)) hge]
    ring
  linarith [hD_const N]

/-- **Prefix-truncation obstruction**: for `k ≥ 2`, if `A = ⋃ i, [t (2 * i), t (2 * i + 1))` with
`StrictMono t` satisfies `t (i + a) = k * t i` for all `i ≥ i₀` where `a` is odd and `i₀` is even,
then the prefix-truncated set `A \ [0, t i₀)` does not belong to `Set.equalWeightedRepSet k`. -/
theorem diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {a i₀ : ℕ} (ha : Odd a)
    (hi₀ : Even i₀) (hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i) :
    A \ Set.Ico 0 (t i₀) ∉ Set.equalWeightedRepSet k := fun hmem ↦ by
  obtain ⟨m₀, hm₀⟩ := hi₀
  let u : ℕ → ℕ := fun j ↦ t (i₀ + j)
  have hu : StrictMono u := fun j₁ j₂ hj ↦ ht (by omega)
  have hAu : A \ Set.Ico 0 (t i₀) = ⋃ j : ℕ, Set.Ico (u (2 * j)) (u (2 * j + 1)) := by
    ext x
    rw [Set.mem_sdiff, hAt, Set.mem_iUnion, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨fun ⟨⟨i, hx_lo, hx_hi⟩, hnot_lt⟩ ↦ ?_, fun ⟨j, hx_lo, hx_hi⟩ ↦ ?_⟩
    · have hti₀_le : t i₀ ≤ x := not_lt.mp fun hlt ↦ hnot_lt ⟨Nat.zero_le x, hlt⟩
      have hm₀_le : m₀ ≤ i := not_lt.mp fun hlt ↦
        not_le_of_gt hx_hi ((ht.monotone (by omega : 2 * i + 1 ≤ i₀)).trans hti₀_le)
      refine ⟨i - m₀, ?_, ?_⟩
      · dsimp only [u]
        rwa [show i₀ + 2 * (i - m₀) = 2 * i by omega]
      · dsimp only [u]
        rwa [show i₀ + (2 * (i - m₀) + 1) = 2 * i + 1 by omega]
    · refine ⟨⟨m₀ + j, ?_, ?_⟩, fun ⟨_, hlt⟩ ↦
        not_le_of_gt hlt ((ht.monotone (Nat.le_add_right i₀ (2 * j))).trans hx_lo)⟩
      · rw [show 2 * (m₀ + j) = i₀ + 2 * j by omega]
        exact hx_lo
      · rw [show 2 * (m₀ + j) + 1 = i₀ + (2 * j + 1) by omega]
        exact hx_hi
  exact not_forall_block_mul_of_mem_equalWeightedRepSet hk hmem hu hAu ha fun j ↦ by
    simpa [u, Nat.add_assoc] using hshift (i₀ + j) (Nat.le_add_right i₀ j)

/-- **Prefix-truncation obstruction (arbitrary threshold `i₀`)**: for `k ≥ 2`, if
`A = ⋃ i, [t (2 * i), t (2 * i + 1))` with `StrictMono t` satisfies `t (i + a) = k * t i` for all
`i ≥ i₀` where `a` is odd, then the prefix-truncated set `A \ [0, t i₀)` does not belong to
`Set.equalWeightedRepSet k`. -/
theorem diff_Ico_zero_notMem_equalWeightedRepSet_of_eventually_block_mul {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {a i₀ : ℕ} (ha : Odd a)
    (hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i) :
    A \ Set.Ico 0 (t i₀) ∉ Set.equalWeightedRepSet k := by
  by_cases hi₀ : Even i₀
  · exact diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul hk ht hAt ha hi₀ hshift
  · have hev1 : Even (i₀ + 1) := by rwa [Nat.even_add_one]
    have hAu : A \ Set.Ico 0 (t i₀) = A \ Set.Ico 0 (t (i₀ + 1)) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ico, zero_le, true_and, not_lt]
      refine ⟨fun ⟨hxA, hle⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hle⟩ ↦
        ⟨hxA, (ht (Nat.lt_succ_self i₀)).le.trans hle⟩⟩
      by_contra hlt
      push Not at hlt
      exact hi₀ ((Set.mem_iff_even_of_mem_block_Ico ht hAt ⟨hle, hlt⟩).mp hxA)
    rw [hAu]
    exact diff_Ico_zero_notMem_equalWeightedRepSet_of_even_block_mul hk ht hAt ha hev1
      fun i hi ↦ hshift i (Nat.le_of_succ_le hi)

/-- **Eventual explicit linear lower bound (arbitrary threshold `i₀`)**: if `k ≥ 2`,
`A ∈ Set.equalWeightedRepSet k` has alternating half-open block decomposition
`A = ⋃ i, [t (2 * i), t (2 * i + 1))` with `StrictMono t`, `a` is odd with `t (i + a) = k * t i`
for all `i ≥ i₀`, and `g` is odd with `4 * (t (2 * i₀ + a + 2) - t (2 * i₀)) < k ^ g`, then
eventually `(n : ℝ) / (k ^ 5 * t (2 * i₀ + a) * (k ^ g + 2)) - (k ^ g + 1) ≤
A.weightedRepCount 1 k n`. -/
theorem eventually_weightedRepCount_ge_linear_of_eventually_block_mul {k : ℕ} (hk : 2 ≤ k)
    {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) {t : ℕ → ℕ} (ht : StrictMono t)
    (hAt : A = ⋃ i : ℕ, Set.Ico (t (2 * i)) (t (2 * i + 1))) {a i₀ : ℕ} (ha : Odd a)
    (hshift : ∀ i : ℕ, i₀ ≤ i → t (i + a) = k * t i)
    {g : ℕ} (hg : Odd g) (hT : 4 * (t (2 * i₀ + a + 2) - t (2 * i₀)) < k ^ g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / ((k ^ 5 * t (2 * i₀ + a) * (k ^ g + 2) : ℕ) : ℝ) - ((k ^ g + 1 : ℕ) : ℝ) ≤
        (A.weightedRepCount 1 k n : ℝ) :=
  eventually_weightedRepCount_ge_linear_of_even_block_mul hk hA ht hAt ha (even_two_mul i₀)
    (fun i hi ↦ hshift i (by omega)) hg hT

end BlockLowerBound

end Papers.arxiv_2306_16820

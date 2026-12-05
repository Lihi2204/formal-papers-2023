module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.DegreeThreeEven

/-!
# Explicit Degree-Three Siegel Series: Cleared Geometric Sums and $d = 2$

This module develops cleared-denominator geometric-sum lemmas, exports the $n = 3$ partition
invariant lemmas publicly, and proves Theorem 6.3 at $n = 3$, $d = 2$ (both parities of
$e_1 + e_2$) for Masahiro Watanabe, *On the calculation of the ramified Siegel series*
(`arXiv:2302.04429`), under standard Lean axioms.

## Source correspondence

- `main.tex` lines 1531–1546 (Theorem 6.3, $d = 2$).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section ClearedGeometricSums

private lemma cont_zpow {r : ℂ} (hr : r ≠ 0) (m : ℤ) : ContinuousAt (fun x : ℂ ↦ x ^ m) r :=
  continuousAt_zpow₀ r m (Or.inl hr)

private lemma cont_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {r : ℂ}
    (hf : ∀ k ∈ S, ContinuousAt (f k) r) : ContinuousAt (fun x ↦ ∑ k ∈ S, f k x) r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma eq_of_sq1 {r : ℂ} {f g : ℂ → ℂ} (hf : ContinuousAt f r) (hg : ContinuousAt g r)
    (h : ∀ x : ℂ, x ≠ 0 → 1 - x ^ 2 ≠ 0 → (1 - x ^ 2) * f x = g x) :
    (1 - r ^ 2) * f r = g r := by
  have hid : ContinuousAt (fun x : ℂ ↦ x) r := continuousAt_id
  refine eq_of_punctured_eq ((Set.finite_singleton 0).union (finite_setOf_pow_eq (by decide) 1))
    ((tendsto_const_nhds.sub (hid.pow 2)).mul hf) hg
    fun x hx ↦ h x (fun h0 ↦ hx (Or.inl h0)) fun h1 ↦ hx (Or.inr (sub_eq_zero.mp h1).symm)

/-- Cleared-denominator finite geometric sum $\sum_{k=a}^b r^k$ for $a \le b + 1$, $r \ne 0$. -/
theorem mul_zpow_sum_Icc {r : ℂ} (hr0 : r ≠ 0) {a b : ℤ} (hab : a ≤ b + 1) :
    (1 - r) * ∑ k ∈ Finset.Icc a b, r ^ k = r ^ a - r ^ (b + 1) := by
  have hid : ContinuousAt (fun x : ℂ ↦ x) r := continuousAt_id
  refine eq_of_punctured_eq (S := ({0, 1} : Set ℂ)) (by simp)
    ((tendsto_const_nhds.sub hid).mul (cont_sum _ fun k _ ↦ cont_zpow hr0 k))
    ((cont_zpow hr0 a).sub (cont_zpow hr0 (b + 1))) fun x hx ↦ ?_
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx (by simp [sub_eq_zero.mp h])
  rw [zpow_sum_Icc (fun h ↦ hx (by simp [h])) hx1 hab, mul_div_cancel₀ _ hx1]; rfl

/-- Cleared-denominator parity-filtered geometric sum over $k \in [a, b]$ with
$2 \mid (k - p)$. -/
theorem mul_zpow_sum_Icc_filter_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) :
    (1 - r ^ 2) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
      if a ≤ b then
        let lo := if (2 : ℤ) ∣ (a - p) then a else a + 1
        let hi := if (2 : ℤ) ∣ (b - p) then b else b - 1
        r ^ lo - r ^ (hi + 2)
      else 0 := by
  refine eq_of_sq1 (f := fun x : ℂ ↦ ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)),
      x ^ k)
    (g := fun x : ℂ ↦ if a ≤ b then x ^ (if (2 : ℤ) ∣ (a - p) then a else a + 1) -
      x ^ ((if (2 : ℤ) ∣ (b - p) then b else b - 1) + 2) else 0)
    (cont_sum _ fun k _ ↦ cont_zpow hr0 k)
    (by by_cases hab : a ≤ b <;> simp only [hab, ↓reduceIte]
        · exact (cont_zpow hr0 _).sub (cont_zpow hr0 _)
        · exact continuousAt_const) fun x hx0 hx2 ↦ ?_
  rw [zpow_sum_Icc_filter_dvd hx0 hx2 a b p]
  by_cases hab : a ≤ b <;> simp only [hab, ↓reduceIte, mul_div_cancel₀ _ hx2, mul_zero]

/-- Cleared-denominator parity-filtered geometric sum over $k \in [a, b]$ with
$\neg (2 \mid (k - p))$. -/
theorem mul_zpow_sum_Icc_filter_not_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) :
    (1 - r ^ 2) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k =
      if a ≤ b then
        let lo := if ¬ (2 : ℤ) ∣ (a - p) then a else a + 1
        let hi := if ¬ (2 : ℤ) ∣ (b - p) then b else b - 1
        r ^ lo - r ^ (hi + 2)
      else 0 := by
  have heq : ∀ k : ℤ, (¬ (2 : ℤ) ∣ (k - p)) ↔ (2 : ℤ) ∣ (k - (p + 1)) := fun k ↦ by omega
  simp_rw [heq]; exact mul_zpow_sum_Icc_filter_dvd hr0 a b (p + 1)

/-- Cleared-denominator 2D triangular parity-filtered geometric sum over $a \le l_0 < l_1 \le b'$
with $\neg (2 \mid (l_0 - p))$ and $\neg (2 \mid (l_1 - p))$, assuming $b \le b'$. -/
theorem mul_zpow_sum_Icc_tri_not_dvd {r₀ r₁ : ℂ} (_hr₀0 : r₀ ≠ 0) (hr₁0 : r₁ ≠ 0)
    {a b b' : ℤ} (_hbb' : b ≤ b') (p : ℤ) :
    (1 - r₁ ^ 2) *
      ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)),
        r₀ ^ l₀ *
          ∑ l₁ ∈ (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₁ ^ l₁ =
      let hi₁ := if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1
      let S₀₁ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), (r₀ * r₁) ^ l₀
      let S₀ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₀ ^ l₀
      r₁ ^ 2 * S₀₁ - r₁ ^ (hi₁ + 2) * S₀ := by
  let Ff : Finset ℤ := (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p))
  let hi₁ := if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1
  have hid : ContinuousAt (fun x : ℂ ↦ x) r₁ := continuousAt_id
  refine eq_of_sq1
    (f := fun x : ℂ ↦ ∑ l₀ ∈ Ff, r₀ ^ l₀ *
      ∑ l₁ ∈ (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), x ^ l₁)
    (g := fun x : ℂ ↦ x ^ 2 * ∑ l₀ ∈ Ff, (r₀ * x) ^ l₀ - x ^ (hi₁ + 2) * ∑ l₀ ∈ Ff, r₀ ^ l₀)
    (cont_sum _ fun _ _ ↦ tendsto_const_nhds.mul (cont_sum _ fun l₁ _ ↦ cont_zpow hr₁0 l₁))
    (((hid.pow 2).mul (cont_sum _ fun l₀ _ ↦ (tendsto_const_nhds.mul hid).zpow₀ l₀
        (Or.inl (mul_ne_zero _hr₀0 hr₁0)))).sub
      ((cont_zpow hr₁0 _).mul tendsto_const_nhds)) fun x hx0 hx2 ↦ ?_
  rw [zpow_sum_Icc_tri_not_dvd _hr₀0 hx0 hx2 _hbb' p, mul_div_cancel₀ _ hx2]

end ClearedGeometricSums

section DegreeThreeInvariants

/-- Values of `twoCycleCount` on all four involutions in $\mathfrak{S}_3$. -/
theorem twoCycleCount_three_vals :
    twoCycleCount (1 : Equiv.Perm (Fin 3)) = 0 ∧ twoCycleCount (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      twoCycleCount (Equiv.swap (0 : Fin 3) 2) = 1 ∧
      twoCycleCount (Equiv.swap (1 : Fin 3) 2) = 1 := by simp only [twoCycleCount_def]; decide

/-- Values of `partitionInversion` on all 13 ordered partitions in `sigmaPartitions 3 1`. -/
theorem partitionInversion_three_id_vals :
    partitionInversion [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1, 2}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0, 2}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      partitionInversion [({0, 1} : Finset (Fin 3)), {2}] = 2 ∧
      partitionInversion [({0, 2} : Finset (Fin 3)), {1}] = 1 ∧
      partitionInversion [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1}, {2}] = 3 ∧
      partitionInversion [({0} : Finset (Fin 3)), {2}, {1}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0}, {2}] = 2 ∧
      partitionInversion [({1} : Finset (Fin 3)), {2}, {0}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0}, {1}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {1}, {0}] = 0 := by
  simp only [partitionInversion_def]; decide

/-- Values of `partitionInversion` on $\sigma$-stable partitions for transpositions in
$\mathfrak{S}_3$. -/
theorem partitionInversion_three_swap_vals :
    partitionInversion [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      partitionInversion [({0, 1} : Finset (Fin 3)), {2}] = 2 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      partitionInversion [({0, 2} : Finset (Fin 3)), {1}] = 1 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0, 2}] = 1 ∧
      partitionInversion [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1, 2}] = 2 := by
  rcases partitionInversion_three_id_vals with ⟨h0, h1, h2, h3, h4, h5, h6, -, -, -, -, -, -⟩
  exact ⟨h0, h4, h3, h5, h2, h6, h1⟩

/-- Vanishing of `sigmaCrossing` for the identity permutation on `Fin 3`. -/
theorem sigmaCrossing_three_id_zero (L : List (Finset (Fin 3))) :
    sigmaCrossing (1 : Equiv.Perm (Fin 3)) L = 0 := by
  rw [sigmaCrossing_def]
  exact Finset.sum_eq_zero fun l _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun ⟨_, _⟩ _ ⟨h1, h2, _⟩ ↦ lt_asymm h1 (by simpa using h2))

/-- Values of `sigmaCrossing` on all 9 transposition pairs `(swap, L)` in degree 3. -/
theorem sigmaCrossing_three_swap_vals :
    sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({0, 1} : Finset (Fin 3)), {2}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({0, 1, 2} : Finset (Fin 3))] = 1 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({0, 2} : Finset (Fin 3)), {1}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({1} : Finset (Fin 3)), {0, 2}] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0} : Finset (Fin 3)), {1, 2}] = 0 := by
  simp only [sigmaCrossing_def]; decide

/-- Values of `tailCount` for a 1-block partition of `Fin 3`. -/
theorem tailCount_three_len1 {S : Finset (Fin 3)} (hS : S.card = 3) :
    tailCount [S] 0 = 3 ∧ tailCount [S] 1 = 0 := by simp [tailCount_def, hS]

/-- Values of `tailCount` for a `(1, 2)`-block partition of `Fin 3`. -/
theorem tailCount_three_1_2 {S T : Finset (Fin 3)} (h1 : S.card = 1) (h2 : T.card = 2) :
    tailCount [S, T] 0 = 3 ∧ tailCount [S, T] 1 = 2 ∧ tailCount [S, T] 2 = 0 := by
  simp [tailCount_def, h1, h2]

/-- Values of `tailCount` for a `(2, 1)`-block partition of `Fin 3`. -/
theorem tailCount_three_2_1 {S T : Finset (Fin 3)} (h1 : S.card = 2) (h2 : T.card = 1) :
    tailCount [S, T] 0 = 3 ∧ tailCount [S, T] 1 = 1 ∧ tailCount [S, T] 2 = 0 := by
  simp [tailCount_def, h1, h2]

/-- Values of `tailCount` for a `(1, 1, 1)`-block partition of `Fin 3`. -/
theorem tailCount_three_1_1_1 {S T U : Finset (Fin 3)} (h1 : S.card = 1) (h2 : T.card = 1)
    (h3 : U.card = 1) : tailCount [S, T, U] 0 = 3 ∧ tailCount [S, T, U] 1 = 2 ∧
      tailCount [S, T, U] 2 = 1 ∧ tailCount [S, T, U] 3 = 0 := by
  simp [tailCount_def, h1, h2, h3]

/-- Value of `tailTriangular` for a 1-block partition of `Fin 3`. -/
theorem tailTriangular_three_len1 {S : Finset (Fin 3)} (hS : S.card = 3) :
    tailTriangular [S] 0 = 6 := by simp [tailTriangular_def, tailCount_def, hS]

/-- Values of `tailTriangular` for a `(1, 2)`-block partition of `Fin 3`. -/
theorem tailTriangular_three_1_2 {S T : Finset (Fin 3)} (h1 : S.card = 1) (h2 : T.card = 2) :
    tailTriangular [S, T] 0 = 6 ∧ tailTriangular [S, T] 1 = 3 := by
  simp [tailTriangular_def, tailCount_def, h1, h2]

/-- Values of `tailTriangular` for a `(2, 1)`-block partition of `Fin 3`. -/
theorem tailTriangular_three_2_1 {S T : Finset (Fin 3)} (h1 : S.card = 2) (h2 : T.card = 1) :
    tailTriangular [S, T] 0 = 6 ∧ tailTriangular [S, T] 1 = 1 := by
  simp [tailTriangular_def, tailCount_def, h1, h2]

/-- Values of `tailTriangular` for a `(1, 1, 1)`-block partition of `Fin 3`. -/
theorem tailTriangular_three_1_1_1 {S T U : Finset (Fin 3)} (h1 : S.card = 1) (h2 : T.card = 1)
    (h3 : U.card = 1) : tailTriangular [S, T, U] 0 = 6 ∧ tailTriangular [S, T, U] 1 = 3 ∧
      tailTriangular [S, T, U] 2 = 1 := by
  simp [tailTriangular_def, tailCount_def, h1, h2, h3]

/-- Block lower bound on a singleton fixed block `{i}` in degree 3. -/
theorem blockLowerBound_three_single (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (hi : σ i = i)
    (e : Fin 3 → ℤ) : blockLowerBound σ ({i} : Finset (Fin 3)) e = e i + 1 := by
  rw [blockLowerBound_of_nonempty _ ⟨i, Finset.mem_singleton_self i⟩, Finset.inf'_singleton]
  simp [hi]

/-- Block lower bound on `{a, b}` under `1` when `e a ≤ e b`. -/
theorem blockLowerBound_three_pair_id (a b : Fin 3) (e : Fin 3 → ℤ) (he : e a ≤ e b) :
    blockLowerBound (1 : Equiv.Perm (Fin 3)) ({a, b} : Finset (Fin 3)) e = e a + 1 := by
  rw [blockLowerBound_of_nonempty _ ⟨a, Finset.mem_insert_self a {b}⟩]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_insert_self a {b})).trans (by simp))
    (Finset.le_inf' _ _ fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · rw [Finset.mem_singleton.mp hi]
        simp only [Equiv.Perm.one_apply, lt_self_iff_false, ↓reduceIte]
        omega)

/-- Block lower bound on `{a, b}` under `Equiv.swap a b` when `a < b` and `e a ≤ e b`. -/
theorem blockLowerBound_three_pair_swap {a b : Fin 3} (hab : a < b) (e : Fin 3 → ℤ)
    (he : e a ≤ e b) : blockLowerBound (Equiv.swap a b) ({a, b} : Finset (Fin 3)) e = e a := by
  rw [blockLowerBound_of_nonempty _ ⟨a, Finset.mem_insert_self a {b}⟩]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_insert_self a {b})).trans (by simp [hab]))
    (Finset.le_inf' _ _ fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hab]
      · rw [Finset.mem_singleton.mp hi]
        simp [lt_asymm hab]
        omega)

/-- Collapse a `nuIndexSet` sum of length `k = 1` in any degree `n` to `Finset.Icc`. -/
theorem sum_nuIndexSet_one_blk {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n)))
    (e : Fin n → ℤ) (g : (Fin 1 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 1 e, g ν) =
      ∑ v ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-1), g (fun _ ↦ v) := by
  have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
    ext m; simp [Subsingleton.elim m 0]
  refine Finset.sum_bij (fun ν _ ↦ ν 0)
    (fun ν hν ↦ by simpa [hfilt] using (mem_nuIndexSet_iff.mp hν).2 0)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h)
    (fun v hv ↦ ⟨fun _ ↦ v, mem_nuIndexSet_iff.mpr ⟨fun l hl ↦ by omega, fun l ↦ by
      rw [Subsingleton.elim l 0]; simpa [hfilt] using Finset.mem_Icc.mp hv⟩, rfl⟩)
    (fun ν _ ↦ congrArg g (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ rfl))

end DegreeThreeInvariants

section DegreeThreeTwoReduction

private lemma zpow_even_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Even (a - b)) :
    x ^ a = x ^ b := by
  rw [show a = b + (a - b) by omega, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_even_eq_one hx h, mul_one]

private lemma zpow_odd_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Odd (a - b)) :
    x ^ a = x * x ^ b := by
  rw [show a = b + (a - b) by omega, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_odd_eq_self hx h, mul_comm]

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma xi_nonneg_singleton (q : ℕ) (χu : 𝒪[F]ˣ → ℂ) (χneg : ℂ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i j : Fin 3) (lam : ℤ) (hnn : 0 ≤ e i + lam)
    (hB : oddNegIndexSet e i lam = {j}) :
    xiFactorChi q χu χneg α e i lam = χu (α j) * (1 - (q : ℂ)⁻¹) * χneg := by
  rw [xiFactorChi_def]; dsimp only; rw [hB]
  simp [hnn, Nat.not_even_one]; ring

private lemma xi_m1_empty (q : ℕ) (χu : 𝒪[F]ˣ → ℂ) (χneg : ℂ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i : Fin 3) (hB : oddNegIndexSet e i (-e i - 1) = ∅) :
    xiFactorChi q χu χneg α e i (-e i - 1) = χu (α i) * χneg := by
  rw [xiFactorChi_def]; dsimp only; rw [hB]; simp [show e i + (-e i - 1) = -1 by omega]

private lemma xi_m1_singleton (q : ℕ) (χu : 𝒪[F]ˣ → ℂ) (χneg : ℂ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i j : Fin 3) (hB : oddNegIndexSet e i (-e i - 1) = {j}) :
    xiFactorChi q χu χneg α e i (-e i - 1) = -(χu (α j) * χneg * (q : ℂ) ^ (-(1 : ℂ) / 2)) := by
  rw [xiFactorChi_def]; dsimp only; rw [hB]; simp [show e i + (-e i - 1) = -1 by omega]; ring

private lemma xi_m1_pair (q : ℕ) (χu : 𝒪[F]ˣ → ℂ) (χneg : ℂ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i : Fin 3) (hB : oddNegIndexSet e i (-e i - 1) = {0, 1}) :
    xiFactorChi q χu χneg α e i (-e i - 1) = χu (α 0) * χu (α 1) * χu (α i) * χneg ^ 2 := by
  rw [xiFactorChi_def]; dsimp only; rw [hB]
  simp [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), show e i + (-e i - 1) = -1 by omega]; ring

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private noncomputable def d2BlockSum (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (i : Fin 3) : ℂ :=
  ∑ lam ∈ Finset.Icc (-e i - 1) (-1), chiNegOne h2u ϖ ^ lam * (Nat.card 𝓀[F] : ℂ) ^
    ((lam : ℂ) * (s - 1) + (rhoTildeTwo (1 : Equiv.Perm (Fin 3)) {i} e lam : ℂ) / 2) *
    xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

private lemma d2_k_sum_one (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3))) (i : Fin 3)
    (hL0 : L.getD 0 ∅ = {i}) (hσi : σ i = i) (htc0 : tailCount L 0 = 3)
    (htc1 : tailCount L 1 = 2) (htt0 : tailTriangular L 0 = 6) (htt1 : tailTriangular L 1 = 3)
    (hfilt : (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = 2) = {1}) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (∑ k ∈ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = 2),
      q ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
      (((1 - q⁻¹) ^ (∑ l ∈ Finset.Ico k L.length, blockFixedCount σ (L.getD l ∅)) *
          q ^ tailTriangular L k) / ∏ l ∈ Finset.Ico k L.length, (q ^ tailTriangular L l - 1)) *
      ∑ ν ∈ nuIndexSet σ L k e, ∏ l : Fin k,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
        q ^ ((ν l : ℂ) * (((s + 2) * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
            ((s + 2) * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
          (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
        ∏ x ∈ (L.getD l.val ∅).filter (fun x ↦ σ x = x),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e x lam) =
    q ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
      (((1 - q⁻¹) ^ (∑ l ∈ Finset.Ico 1 L.length, blockFixedCount σ (L.getD l ∅)) * q ^ 3) /
        ∏ l ∈ Finset.Ico 1 L.length, (q ^ tailTriangular L l - 1)) * d2BlockSum h2u ϖ α e s i := by
  dsimp only; rw [hfilt, Finset.sum_singleton, htt1]; congr 1
  rw [sum_nuIndexSet_one_blk, hL0, blockLowerBound_three_single σ i hσi e, d2BlockSum,
    show -(e i + 1) = -e i - 1 by omega]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hrho : rhoTildeTwo σ {i} e lam = rhoTildeTwo (1 : Equiv.Perm (Fin 3)) {i} e lam := by
    simp only [rhoTildeTwo_def, Finset.sum_singleton]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sigmaShift_fixed hσi k, sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 3))) rfl k]
  have hf1 : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
    ext m; simp [Subsingleton.elim m 0]
  have hfs : ({i} : Finset (Fin 3)).filter (fun x ↦ σ x = x) = {i} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact hσi
  simp only [Fin.prod_univ_one, Fin.val_zero, hL0, htc0, htc1, htt0, Nat.cast_ofNat,
    show (3 : ℤ) - 2 = 1 by rfl, mul_one, hfs, hf1, Finset.prod_singleton, Finset.sum_singleton,
    hrho]
  congr 2; congr 2; ring

private lemma filt_tc_eq_one (L : List (Finset (Fin 3))) (hn : L.length = 2 ∨ L.length = 3)
    (h1 : tailCount L 1 = 2) (h2 : tailCount L 2 ≤ 1) (h3 : tailCount L 3 = 0)
    (h0 : tailCount L 0 = 3) :
    (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = 2) = {1} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  exact ⟨fun ⟨hk, hv⟩ ↦ by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
    rfl | rfl | rfl | rfl <;> omega, by rintro rfl; exact ⟨by omega, h1⟩⟩

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private lemma oddNegIndexSet_three_mem (e : Fin 3 → ℤ) (i k : Fin 3) (lam : ℤ) :
    k ∈ oddNegIndexSet e i lam ↔ (k < i ∧ e k + lam < 0 ∧ Odd (e k - lam)) ∨
      (i < k ∧ e k + lam + 2 < 0 ∧ Odd (e k - lam)) := by
  simp only [mem_oddNegIndexSet_iff, ← even_iff_two_dvd, Int.not_even_iff_odd]

private lemma oddNegIndexSet_three_zero (e : Fin 3 → ℤ) {lam : ℤ} (hlam : -e 1 - 2 ≤ lam)
    (he12 : e 1 ≤ e 2) : oddNegIndexSet e (0 : Fin 3) lam = ∅ := by
  ext k; rcases fin3_cases k with rfl | rfl | rfl <;> simp <;> omega

private lemma oddNegIndexSet_three_top (e : Fin 3 → ℤ) (i : Fin 3) (hi : i ≠ 0) {lam : ℤ}
    (h1 : i = 1 → -e 1 - 2 ≤ lam) (h2 : i = 2 → 0 ≤ e 1 + lam) (he12 : e 1 ≤ e 2) :
    oddNegIndexSet e i lam = if e 0 + lam < 0 ∧ Odd (e 0 - lam) then {0} else ∅ := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals
    ext k; rcases fin3_cases k with rfl | rfl | rfl <;> split_ifs with h <;>
      simp +decide only [oddNegIndexSet_three_mem, true_and, false_and, or_false, false_or] <;>
      first | tauto | exact iff_false_intro (fun ⟨hl, _⟩ ↦ by omega)

private lemma oddNegIndexSet_three_two_bot_even (e : Fin 3 → ℤ) (hev : Even (e 0 + e 1))
    {lam : ℤ} (hlam0 : e 0 + lam < 0) (hlam1 : e 1 + lam < 0) :
    oddNegIndexSet e (2 : Fin 3) lam = if Odd (e 0 - lam) then {0, 1} else ∅ := by
  have hsame : Odd (e 0 - lam) ↔ Odd (e 1 - lam) := by
    rcases hev with ⟨r, hr⟩
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + r - e 0, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + e 0 - r, by omega⟩⟩
  ext k; rcases fin3_cases k with rfl | rfl | rfl <;> split_ifs with h <;>
    simp +decide only [oddNegIndexSet_three_mem] <;> tauto

private lemma oddNegIndexSet_three_two_bot_odd (e : Fin 3 → ℤ) (hodd : Odd (e 0 + e 1))
    {lam : ℤ} (hlam0 : e 0 + lam < 0) (hlam1 : e 1 + lam < 0) :
    oddNegIndexSet e (2 : Fin 3) lam = if Odd (e 0 - lam) then {0} else {1} := by
  have hopp : Odd (e 0 - lam) ↔ ¬ Odd (e 1 - lam) := by
    rcases hodd with ⟨r, hr⟩
    refine ⟨fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ by omega, fun h ↦ ?_⟩
    rcases Int.not_odd_iff_even.mp h with ⟨n, hn⟩; exact ⟨r - lam - n, by omega⟩
  ext k; rcases fin3_cases k with rfl | rfl | rfl <;> split_ifs with h <;>
    simp +decide only [oddNegIndexSet_three_mem] <;> tauto

private lemma rhoTildeTwo_three_zero (e : Fin 3 → ℤ) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) :
    rhoTildeTwo 1 {0} e (-e 0 - 1) = -1 := by
  rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_three]
  simp [sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 3))) rfl]; omega

private lemma rhoTildeTwo_three_one (e : Fin 3 → ℤ) (he12 : e 1 ≤ e 2) {lam : ℤ}
    (hlam0 : lam ≤ -e 0) (hlam1 : -e 1 - 2 ≤ lam) :
    rhoTildeTwo 1 {1} e lam = e 0 + lam + min (e 1 + lam) 0 := by
  rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_three]
  simp [sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 3))) rfl]; omega

private lemma rhoTildeTwo_three_two (e : Fin 3 → ℤ) {lam : ℤ} (hlam0 : lam ≤ -e 0) :
    rhoTildeTwo 1 {2} e lam = e 0 + lam + min (e 1 + lam) 0 + min (e 2 + lam) 0 := by
  rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_three]
  simp [sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 3))) rfl]; omega

private lemma d2_top_Icc_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he12 : e 1 ≤ e 2) (s : ℂ) (i : Fin 3)
    (hi : i = 1 ∨ i = 2) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (∑ lam ∈ Finset.Icc (-e 1) (-1), chiNegOne h2u ϖ ^ lam *
      q ^ ((lam : ℂ) * (s - 1) + (rhoTildeTwo 1 {i} e lam : ℂ) / 2) *
      xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) =
      chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) * (1 - q⁻¹) * q ^ ((e 0 : ℂ) / 2) *
        ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)),
          (q ^ (s - 1 / 2)) ^ lam := by
  dsimp only
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hei : e 1 ≤ e i := by rcases hi with rfl | rfl <;> omega
  have hBt (lam : ℤ) (hl : -e 1 ≤ lam) :
      oddNegIndexSet e i lam = if e 0 + lam < 0 ∧ Odd (e 0 - lam) then {0} else ∅ := by
    rcases hi with rfl | rfl
    · exact oddNegIndexSet_three_top e 1 (by decide) (fun _ ↦ by omega) (fun h ↦ by cases h) he12
    · exact oddNegIndexSet_three_top e 2 (by decide) (fun h ↦ by cases h) (fun _ ↦ by omega) he12
  have hrt (lam : ℤ) (hl : -e 1 ≤ lam) (hu : lam ≤ -e 0 - 1) :
      rhoTildeTwo 1 {i} e lam = e 0 + lam := by
    rcases hi with rfl | rfl
    · rw [rhoTildeTwo_three_one e he12 (by omega) (by omega), min_eq_right (by omega), add_zero]
    · rw [rhoTildeTwo_three_two e (by omega), min_eq_right (by omega), min_eq_right (by omega)]
      ring
  rw [← Finset.sum_subset (s₁ := Finset.Icc (-e 1) (-e 0 - 1)) (fun _ hx ↦ by
        have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun lam hl hnm ↦ by
        have := Finset.mem_Icc.mp hl; simp only [Finset.mem_Icc, not_and, not_le] at hnm
        rw [xiFactorChi_def]; dsimp only; rw [hBt lam (by omega)]
        simp [show ¬ (e 0 + lam < 0) by omega, show 0 ≤ e i + lam by omega]),
    ← Finset.sum_filter_of_ne (p := fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)) (fun lam hl hne ↦ by
      by_contra h; apply hne; have := Finset.mem_Icc.mp hl
      have hne' : ¬ Odd (e 0 - lam) := Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (by omega))
      rw [xiFactorChi_def]; dsimp only; rw [hBt lam (by omega)]
      simp [hne', show 0 ≤ e i + lam by omega]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have := Finset.mem_Icc.mp (Finset.mem_filter.mp hlam).1
  have hodd : Odd (e 0 - lam) := Int.not_even_iff_odd.mp
    (even_iff_two_dvd.not.mpr fun hd ↦ (Finset.mem_filter.mp hlam).2 (dvd_sub_comm.mp hd))
  have ⟨m, _⟩ := hodd
  have hBi : oddNegIndexSet e i lam = {0} := by
    rw [hBt lam (by omega)]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, hodd⟩ hn)
  rw [xi_nonneg_singleton _ _ _ _ _ _ 0 lam (by omega) hBi, hrt lam (by omega) (by omega),
    zpow_even_sub (chiNegOne_sq h2u ϖ) (b := e 0 + 1) ⟨-m - 1, by omega⟩, chiUnit_neg,
    show (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (s - 1) + ((e 0 + lam : ℤ) : ℂ) / 2) =
      (Nat.card 𝓀[F] : ℂ) ^ ((e 0 : ℂ) / 2) * ((Nat.card 𝓀[F] : ℂ) ^ (s - 1 / 2)) ^ lam by
      rw [← Complex.cpow_int_mul, ← Complex.cpow_add _ _ hq0]; congr 1; push_cast; ring]; ring

private lemma explicitSiegelSeriesChi_three_two_split (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        (q ^ (-2 : ℤ) * (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) *
            q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) + (1 / 2 : ℂ))) +
          q ^ (-1 : ℤ) * (chiNegOne h2u ϖ ^ (-e 1 - 1) *
            q ^ ((-e 1 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) *
            xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1)) +
          chiNegOne h2u ϖ ^ (-e 2 - 1) *
            q ^ ((-e 2 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2) *
            xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 (-e 2 - 1) +
          (∑ lam ∈ Finset.Icc (-e 2) (-e 1 - 1),
            chiNegOne h2u ϖ ^ lam * q ^ ((lam : ℂ) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 lam) +
          chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) * (1 - q ^ (-2 : ℤ)) *
            q ^ ((e 0 : ℂ) / 2) *
            ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)),
              (q ^ (s - 1 / 2)) ^ lam) := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : q - 1 ≠ 0 := by simpa using pow_sub_one_ne_zero_of_one_lt hq (by decide : 0 < 1)
  have hq3 : q ^ 3 - 1 ≠ 0 := pow_sub_one_ne_zero_of_one_lt hq (by decide)
  have hqm : q ^ (-1 : ℤ) = q⁻¹ := zpow_neg_one q
  have hqm2 : q ^ (-2 : ℤ) = q⁻¹ * q⁻¹ := by
    rw [show (-2 : ℤ) = -1 + -1 by omega, zpow_add₀ hq0, hqm]
  have hred : explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * (q ^ (-2 : ℤ) * d2BlockSum h2u ϖ α e s 0
        + q ^ (-1 : ℤ) * d2BlockSum h2u ϖ α e s 1 + d2BlockSum h2u ϖ α e s 2) := by
    rw [explicitSiegelSeriesChi_def]; dsimp only
    rw [show (3 - 2 : ℕ) = 1 by rfl, pow_one, involutionSet_three, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [sigmaPartitions_three_id, sigmaPartitions_three_swap01, sigmaPartitions_three_swap02,
      sigmaPartitions_three_swap12, List.sum_toFinset _ (by decide),
      List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide),
      List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases twoCycleCount_three_vals with ⟨h2c_id, h2c_01, h2c_02, h2c_12⟩
    rcases partitionInversion_three_id_vals with
      ⟨_, hi1, hi2, hi3, _, _, _, hi7, hi8, hi9, hi10, hi11, hi12⟩
    rcases sigmaCrossing_three_swap_vals with ⟨_, _, hs01_2, _, _, hs02_2, _, _, hs12_2⟩
    have h21_emp (A B : Finset (Fin 3)) (hA : A.card = 2) (hB : B.card = 1) :
        (Finset.range ([A, B].length + 1)).filter (fun k ↦ tailCount [A, B] k = 2) = ∅ := by
      have := tailCount_three_2_1 hA hB; ext k; simp only [Finset.mem_filter, Finset.mem_range,
        Finset.notMem_empty, iff_false, List.length_cons, List.length_nil]
      rintro ⟨hk, hv⟩; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega
    let hk12 (σ : Equiv.Perm (Fin 3)) (B : Finset (Fin 3)) (i : Fin 3) (hB : B.card = 2)
        (hσi : σ i = i) :=
      have htc := tailCount_three_1_2 (Finset.card_singleton i) hB
      have htt := tailTriangular_three_1_2 (Finset.card_singleton i) hB
      d2_k_sum_one h2u ϖ α e s σ [{i}, B] i rfl hσi htc.1 htc.2.1 htt.1 htt.2
        (filt_tc_eq_one [{i}, B] (Or.inl rfl) htc.2.1 (by rw [htc.2.2]; decide) (by simp) htc.1)
    let hk111 (A B C : Finset (Fin 3)) (i : Fin 3) (hA : A = {i}) (hB : B.card = 1)
        (hC : C.card = 1) :=
      have htc := tailCount_three_1_1_1 (by simp [hA]) hB hC
      have htt := tailTriangular_three_1_1_1 (by simp [hA]) hB hC
      d2_k_sum_one h2u ϖ α e s 1 [A, B, C] i (by simp [hA]) rfl htc.1 htc.2.1 htt.1 htt.2.1
        (filt_tc_eq_one [A, B, C] (Or.inr rfl) htc.2.1 (by omega) htc.2.2.2 htc.1)
    have hlen1 : (Finset.range ([({0, 1, 2} : Finset (Fin 3))].length + 1)).filter
        (fun k ↦ tailCount [({0, 1, 2} : Finset (Fin 3))] k = 2) = ∅ := by
      simp only [tailCount_def]; decide
    rw [h2c_id, h2c_01, h2c_02, h2c_12, hlen1, h21_emp {0, 1} {2} (by decide) (by decide),
      h21_emp {0, 2} {1} (by decide) (by decide), h21_emp {1, 2} {0} (by decide) (by decide),
      Finset.sum_empty, hk12 1 {1, 2} 0 (by decide) rfl, hk12 1 {0, 2} 1 (by decide) rfl,
      hk12 1 {0, 1} 2 (by decide) rfl, hk111 {0} {1} {2} 0 rfl (by decide) (by decide),
      hk111 {0} {2} {1} 0 rfl (by decide) (by decide),
      hk111 {1} {0} {2} 1 rfl (by decide) (by decide),
      hk111 {1} {2} {0} 1 rfl (by decide) (by decide),
      hk111 {2} {0} {1} 2 rfl (by decide) (by decide),
      hk111 {2} {1} {0} 2 rfl (by decide) (by decide),
      hk12 (Equiv.swap 0 1) {0, 1} 2 (by decide) (by decide),
      hk12 (Equiv.swap 0 2) {0, 2} 1 (by decide) (by decide),
      hk12 (Equiv.swap 1 2) {1, 2} 0 (by decide) (by decide)]
    have hbf_id (B : Finset (Fin 3)) : blockFixedCount (1 : Equiv.Perm (Fin 3)) B = B.card := by
      simp [blockFixedCount_def]
    have hbf_sw (a b : Fin 3) (hab : a ≠ b) : blockFixedCount (Equiv.swap a b) {a, b} = 0 := by
      simp [blockFixedCount_def, hab, hab.symm]
    simp only [List.length_cons, List.length_nil, show Finset.Ico 1 2 = {1} by decide,
      show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_singleton, Finset.prod_singleton,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      List.getD_cons_succ, List.getD_cons_zero, hi1, hi2, hi3, hi7, hi8, hi9, hi10, hi11, hi12,
      hs01_2, hs02_2, hs12_2, sigmaCrossing_three_id_zero, hbf_id, tailTriangular_def,
      tailCount_def, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Finset.card_singleton,
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide, hbf_sw 0 1 (by decide),
      hbf_sw 0 2 (by decide), hbf_sw 1 2 (by decide), Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
      pow_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_add, pow_one, Nat.cast_one,
      zpow_neg_one, Nat.cast_ofNat]
    have hc2 : (1 - q⁻¹) ^ 2 * q ^ 3 / (q ^ 3 - 1) +
        q⁻¹ * ((1 - q⁻¹) ^ 2 * q ^ 3 / ((q ^ 3 - 1) * (q - 1))) +
        ((1 - q⁻¹) ^ 2 * q ^ 3 / ((q ^ 3 - 1) * (q - 1))) +
        (1 - q⁻¹) * q⁻¹ * (q ^ 3 / (q ^ 3 - 1)) = 1 := by field_simp [hq0, hq1, hq3]; ring
    have hqm3 : q ^ (-3 : ℤ) = q⁻¹ * q⁻¹ * q⁻¹ := by
      rw [show (-3 : ℤ) = -2 + -1 by ring, zpow_add₀ hq0, hqm2, hqm]
    rw [hqm2, hqm3]; congr 1
    linear_combination (d2BlockSum h2u ϖ α e s 0 * (q⁻¹ * q⁻¹) +
      d2BlockSum h2u ϖ α e s 1 * q⁻¹ + d2BlockSum h2u ϖ α e s 2) * hc2
  have h0 : d2BlockSum h2u ϖ α e s 0 = chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) *
      q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) + (1 / 2 : ℂ)) := by
    rw [d2BlockSum, Finset.sum_eq_single (-e 0 - 1)]
    · rw [rhoTildeTwo_three_zero e he01 he12,
        xi_m1_empty _ _ _ _ _ _ (oddNegIndexSet_three_zero e (by omega) he12),
        show ((-e 0 - 1 : ℤ) : ℂ) * (s - 1) + (-1 : ℤ) / 2 =
          -((e 0 : ℂ) + 1) * s + (e 0 : ℂ) + (1 / 2 : ℂ) by push_cast; ring,
        zpow_even_sub (chiNegOne_sq h2u ϖ) (b := e 0 + 1) ⟨-(e 0 + 1), by omega⟩, chiUnit_neg]
      ring
    · intro lam hlam _; have := Finset.mem_Icc.mp hlam; rw [xiFactorChi_def]; dsimp only
      rw [oddNegIndexSet_three_zero e (by omega) he12]; simp [show 0 ≤ e 0 + lam by omega]
    · intro habs; exact (habs (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
  have hins (a : ℤ) (ha : -a - 1 ≤ -1) :
      Finset.Icc (-a - 1) (-1) = insert (-a - 1) (Finset.Icc (-a) (-1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  set Stop := chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) * (1 - q⁻¹) *
    q ^ ((e 0 : ℂ) / 2) * ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter
      (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)), (q ^ (s - 1 / 2)) ^ lam
  have h1 : d2BlockSum h2u ϖ α e s 1 = chiNegOne h2u ϖ ^ (-e 1 - 1) *
        q ^ ((-e 1 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) + Stop := by
    rw [d2BlockSum, hins (e 1) (by omega), Finset.sum_insert (by simp),
      rhoTildeTwo_three_one e he12 (by omega) (by omega), min_eq_left (by omega)]
    exact congrArg₂ (· + ·) (by congr 2; exact congrArg (q ^ ·) (by push_cast; ring))
      (d2_top_Icc_eq h2u ϖ α e he0 he12 s 1 (Or.inl rfl))
  have h2 : d2BlockSum h2u ϖ α e s 2 = chiNegOne h2u ϖ ^ (-e 2 - 1) *
        q ^ ((-e 2 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 (-e 2 - 1) +
      (∑ lam ∈ Finset.Icc (-e 2) (-e 1 - 1),
        chiNegOne h2u ϖ ^ lam * q ^ ((lam : ℂ) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 lam) + Stop := by
    rw [d2BlockSum, hins (e 2) (by omega), Finset.sum_insert (by simp),
      rhoTildeTwo_three_two e (by omega), min_eq_left (by omega), min_eq_left (by omega),
      show Finset.Icc (-e 2) (-1) = Finset.Icc (-e 2) (-e 1 - 1) ∪ Finset.Icc (-e 1) (-1) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega), ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (by congr 2; exact congrArg (q ^ ·) (by push_cast; ring))
        (Finset.sum_congr rfl fun lam hl ↦ by
          have := Finset.mem_Icc.mp hl
          rw [rhoTildeTwo_three_two e (by omega), min_eq_left (by omega), min_eq_right (by omega)]
          congr 2; exact congrArg (q ^ ·) (by push_cast; ring)))
      (d2_top_Icc_eq h2u ϖ α e he0 he12 s 2 (Or.inr rfl))
  rw [hred, h0, h1, h2]; dsimp only [Stop]; congr 1; rw [hqm, hqm2]; ring

private lemma mul_neg2_sum_Icc_filter_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have hm : r ^ (-2 : ℤ) * r ^ 2 = 1 := by rw [← zpow_natCast r 2, ← zpow_add₀ hr0]; norm_num
  rw [show (1 : ℂ) - r ^ (-2 : ℤ) = -(r ^ (-2 : ℤ)) * (1 - r ^ 2) by linear_combination -hm,
    mul_assoc, mul_zpow_sum_Icc_filter_dvd hr0 a b p,
    ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn)]
  dsimp only; rw [mul_sub, neg_mul, neg_mul, ← zpow_add₀ hr0, ← zpow_add₀ hr0,
    show -2 + ((if (2 : ℤ) ∣ (b - p) then b else b - 1) + 2) =
      if (2 : ℤ) ∣ (b - p) then b else b - 1 by ring,
    show -2 + (if (2 : ℤ) ∣ (a - p) then a else a + 1) =
      (if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2 by ring]; ring

private lemma mul_neg2_sum_Icc_filter_not_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if ¬ (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if ¬ (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have heq : ∀ k : ℤ, (¬ (2 : ℤ) ∣ (k - p)) ↔ (2 : ℤ) ∣ (k - (p + 1)) := fun k ↦ by omega
  simp_rw [heq]; exact mul_neg2_sum_Icc_filter_dvd hr0 a b (p + 1) hab

private lemma d2_top_filter_mul {q : ℂ} (hq0 : q ≠ 0) (e : Fin 3 → ℤ) (he01 : e 0 ≤ e 1) (s : ℂ) :
    let r₁ : ℂ := q ^ (s - 1 / 2)
    (1 - q ^ (-2 * s + 1)) *
      ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)),
        r₁ ^ lam =
      if Even (e 0 + e 1) then
        q ^ (-(e 0 + 1 : ℂ) * s + ((e 0 : ℂ) + 1) / 2) -
          q ^ (-(e 1 + 1 : ℂ) * s + ((e 1 : ℂ) + 1) / 2)
      else
        q ^ (-(e 0 + 1 : ℂ) * s + ((e 0 : ℂ) + 1) / 2) -
          q ^ (-(e 1 + 2 : ℂ) * s + ((e 1 : ℂ) + 2) / 2) := by
  dsimp only; set r₁ : ℂ := q ^ (s - 1 / 2)
  have hr₁0 : r₁ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have h1 : r₁ ^ (-2 : ℤ) = q ^ (-2 * s + 1) := by
    dsimp [r₁]; rw [← Complex.cpow_int_mul]; congr 1; push_cast; ring
  have hpow (z : ℤ) : r₁ ^ z = q ^ ((z : ℂ) * s - (z : ℂ) / 2) := by
    dsimp [r₁]; rw [← Complex.cpow_int_mul]; congr 1; ring
  by_cases hlt : -e 1 ≤ -e 0 - 1
  · rw [← h1, mul_neg2_sum_Icc_filter_not_dvd hr₁0 (-e 1) (-e 0 - 1) (e 0) hlt,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (-e 0 - 1 - e 0)) hn)]
    by_cases hev : Even (e 0 + e 1)
    · have ha : (2 : ℤ) ∣ (-e 1 - e 0) := by rcases hev with ⟨m, hm⟩; exact ⟨-m, by omega⟩
      simp only [hev, ↓reduceIte, ha, not_true_eq_false]
      rw [show -e 1 + 1 - 2 = -e 1 - 1 by omega, hpow (-e 0 - 1), hpow (-e 1 - 1)]
      push_cast; ring_nf
    · rcases Int.not_even_iff_odd.mp hev with ⟨m, hm⟩
      have ha : ¬ (2 : ℤ) ∣ (-e 1 - e 0) := by omega
      simp only [hev, ↓reduceIte, ha, not_false_eq_true]
      rw [hpow (-e 0 - 1), hpow (-e 1 - 2)]; push_cast; ring_nf
  · have heq : e 0 = e 1 := by omega
    rw [Finset.Icc_eq_empty hlt, Finset.filter_empty, Finset.sum_empty, mul_zero,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨e 0, by omega⟩ hn), heq, sub_self]

private lemma d2_bot_mul_eval {q X : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (e0 e1 e2 : ℤ) (he12 : e1 ≤ e2) (hodd : Odd (e0 + e1)) :
    let r₂ : ℂ := q ^ s
    let Tbot_odd := ∑ lam ∈ (Finset.Icc (-e2) (-e1 - 1)).filter
      (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e0)), r₂ ^ lam
    let Tbot_ev := ∑ lam ∈ (Finset.Icc (-e2) (-e1 - 1)).filter
      (fun lam ↦ (2 : ℤ) ∣ (lam - e0)), r₂ ^ lam
    ((1 - q ^ (-2 * s)) * Tbot_odd =
      if Even (e1 + e2) then X ^ (e1 + 2) - X ^ (e2 + 2) else X ^ (e1 + 2) - X ^ (e2 + 1)) ∧
    ((1 - q ^ (-2 * s)) * Tbot_ev =
      if Even (e1 + e2) then X ^ (e1 + 1) - X ^ (e2 + 1) else X ^ (e1 + 1) - X ^ (e2 + 2)) := by
  dsimp only; set r₂ : ℂ := q ^ s
  have hr₂0 : r₂ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have h1 : r₂ ^ (-2 : ℤ) = q ^ (-2 * s) := by
    dsimp [r₂]; rw [← Complex.cpow_int_mul]; congr 1; push_cast; ring
  have hr₂_pow (z : ℤ) : r₂ ^ z = X ^ (-z) := by
    rw [hX]; dsimp [r₂]; rw [← Complex.cpow_int_mul, ← Complex.cpow_int_mul]
    congr 1; push_cast; ring
  have ⟨m, hm⟩ := hodd; have hb : (2 : ℤ) ∣ (-e1 - 1 - e0) := ⟨-m - 1, by omega⟩
  by_cases hlt : -e2 ≤ -e1 - 1
  · rw [← h1, mul_neg2_sum_Icc_filter_not_dvd hr₂0 (-e2) (-e1 - 1) e0 hlt,
      mul_neg2_sum_Icc_filter_dvd hr₂0 (-e2) (-e1 - 1) e0 hlt]
    by_cases hev : Even (e1 + e2)
    · have ⟨t, ht⟩ := hev; have hnd : ¬ (2 : ℤ) ∣ (-e2 - e0) := by omega
      simp only [hb, not_true_eq_false, ↓reduceIte, hnd, not_false_eq_true, hev, hr₂_pow]
      exact ⟨by rw [show -(-e1 - 1 - 1) = e1 + 2 by omega, show -(-e2 - 2) = e2 + 2 by omega],
        by rw [show -(-e1 - 1) = e1 + 1 by omega, show -(-e2 + 1 - 2) = e2 + 1 by omega]⟩
    · have ⟨t, ht⟩ := Int.not_even_iff_odd.mp hev
      have hd : (2 : ℤ) ∣ (-e2 - e0) := ⟨-m - t + e1 - 1, by omega⟩
      simp only [hb, not_true_eq_false, ↓reduceIte, hd, hev, hr₂_pow]
      exact ⟨by rw [show -(-e1 - 1 - 1) = e1 + 2 by omega, show -(-e2 + 1 - 2) = e2 + 1 by omega],
        by rw [show -(-e1 - 1) = e1 + 1 by omega, show -(-e2 - 2) = e2 + 2 by omega]⟩
  · have heq : e1 = e2 := by omega
    rw [Finset.Icc_eq_empty hlt, Finset.filter_empty, Finset.filter_empty, Finset.sum_empty,
      mul_zero]; simp [heq]

end DegreeThreeTwoReduction

section DegreeThreeTwoMain

private lemma cpow_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2) :
    q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]

private lemma d2_q_to_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (e0 e1 e2 : ℤ) :
    (X ≠ 0 ∧ H ≠ 0 ∧ H ^ (2 : ℤ) = q ∧ q⁻¹ = H ^ (-2 : ℤ) ∧ q ^ (-2 : ℤ) = H ^ (-4 : ℤ) ∧
      q ^ (-1 : ℤ) = H ^ (-2 : ℤ) ∧ H ^ (2 * e0) = (H ^ e0) ^ 2) ∧
    (q ^ ((e0 : ℂ) / 2) = H ^ e0 ∧
      q ^ (-((e0 : ℂ) + 1) * s + (e0 : ℂ) + 1 / 2) = X ^ (e0 + 1) * H ^ (2 * e0 + 1) ∧
      q ^ (-((e0 : ℂ) + 1) * s + (e0 : ℂ) - 1 / 2) = X ^ (e0 + 1) * H ^ (2 * e0 - 1) ∧
      q ^ (-((e0 : ℂ) + 1) * s + (e0 : ℂ)) = X ^ (e0 + 1) * H ^ (2 * e0)) ∧
    (q ^ (-2 * s) = X ^ (2 : ℤ) ∧ q ^ (-2 * s - 1) = X ^ (2 : ℤ) * H ^ (-2 : ℤ) ∧
      q ^ (-2 * s + 1) = X ^ (2 : ℤ) * H ^ (2 : ℤ)) ∧
    (q ^ (-s * ((e1 : ℂ) - (e0 : ℂ)) + ((e1 : ℂ) - (e0 : ℂ)) / 2) = X ^ (e1 - e0) * H ^ (e1 - e0) ∧
      q ^ (-((e2 : ℂ) - (e0 : ℂ)) * s + ((e1 : ℂ) - (e0 : ℂ)) / 2) = X ^ (e2 - e0) * H ^ (e1 - e0) ∧
      q ^ (-s * ((e2 : ℂ) - (e1 : ℂ))) = X ^ (e2 - e1) ∧
      q ^ (-((e1 : ℂ) - (e0 : ℂ) + 1) * s + ((e1 : ℂ) - (e0 : ℂ) + 1) / 2) =
        X ^ (e1 - e0 + 1) * H ^ (e1 - e0 + 1) ∧
      q ^ (-((e2 : ℂ) - (e0 : ℂ) + 1) * s + ((e1 : ℂ) - (e0 : ℂ)) / 2) =
        X ^ (e2 - e0 + 1) * H ^ (e1 - e0)) := by
  have hH2 : H ^ (2 : ℤ) = q := by rw [hH]; exact cpow_half_sq_zpow q
  have hqi : q⁻¹ = H ^ (-2 : ℤ) := by rw [zpow_neg, hH2]
  have hE (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2 := by push_cast; ring) :=
    cpow_XH hq0 s hX hH a b hc
  refine ⟨⟨by rw [hX]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq0),
      by rw [hH]; exact cpow_half_ne_zero hq0, hH2, hqi, by rw [← hH2, ← zpow_mul]; rfl,
      by rw [zpow_neg_one, hqi], by rw [show (2 : ℤ) * e0 = e0 * 2 by ring, zpow_mul, zpow_ofNat]⟩,
    ⟨by simpa using hE 0 e0, by simpa using hE (-(e0 + 1)) (2 * e0 + 1),
      by simpa using hE (-(e0 + 1)) (2 * e0 - 1), by simpa using hE (-(e0 + 1)) (2 * e0)⟩,
    ⟨by simpa using hE (-2) 0, by simpa using hE (-2) (-2), by simpa using hE (-2) 2⟩,
    ⟨by simpa using hE (-(e1 - e0)) (e1 - e0), by simpa using hE (-(e2 - e0)) (e1 - e0),
      by simpa using hE (-(e2 - e1)) 0, by simpa using hE (-(e1 - e0 + 1)) (e1 - e0 + 1),
      by simpa using hE (-(e2 - e0 + 1)) (e1 - e0)⟩⟩

/-- Cleared-denominator form of Theorem 6.3 ($d = 2$, $e_0 + e_1$ even):
$(1 - q^{-2s+1}) \mathrm{Wh}_{3, 2}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_two_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s + 1)) * explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) - (1 / 2 : ℂ)) *
        (chiUnit h2u ϖ (-(α 0)) * q * (1 - q ^ (-2 * s - 1)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
          chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1))) := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  rcases d2_q_to_XH hq0 s hX hH (e 0) (e 1) (e 2) with ⟨⟨hX0, hH0, hH2, _, hq_m2, hq_m1, hH2e0⟩,
    ⟨hq_e0, hq_bd0, hq_rhs0, _⟩, ⟨_, hq_2sm, hq_2sp⟩, ⟨hq_e10, hq_e20, _⟩⟩
  have ⟨r, hr⟩ := hev; have hchi2 := chiNegOne_sq h2u ϖ
  have hbot_zero : (∑ lam ∈ Finset.Icc (-e 2) (-e 1 - 1), chiNegOne h2u ϖ ^ lam *
        q ^ ((lam : ℂ) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 lam) = 0 :=
    Finset.sum_eq_zero fun lam hl ↦ by
      have := Finset.mem_Icc.mp hl
      have hB : Even (oddNegIndexSet e (2 : Fin 3) lam).card := by
        rw [oddNegIndexSet_three_two_bot_even e hev (by omega) (by omega)]; split_ifs <;> decide
      rw [xiFactorChi_def]; dsimp only; simp [show 0 ≤ e 2 + lam by omega, hB]
  have hB1 : oddNegIndexSet e 1 (-e 1 - 1) = {0} := by
    rw [oddNegIndexSet_three_top e 1 (by decide) (fun _ ↦ by omega) (fun h ↦ by cases h) he12]
    exact ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, ⟨r, by omega⟩⟩ hn)
  have hbd1 : chiNegOne h2u ϖ ^ (-e 1 - 1) *
        q ^ ((-e 1 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      -(chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0))) *
        (X ^ (e 1 + 1) * (H ^ e 0 * H ^ e 1 * H⁻¹)) := by
    rw [xi_m1_singleton _ _ _ _ _ _ 0 hB1,
      zpow_even_sub hchi2 (b := e 0 + 1) ⟨-(r + 1), by omega⟩,
      cpow_XH hq0 s hX hH (-(e 1 + 1)) (e 0 + e 1) (by push_cast; ring), neg_neg, zpow_add₀ hH0,
      show q ^ (-(1 : ℂ) / 2) = H⁻¹ by rw [hH, ← Complex.cpow_neg]; congr 1; ring,
      chiUnit_neg]; ring
  set C := X ^ (e 2 + 1) * (H ^ e 0 * H ^ e 1 * H⁻¹)
  have hbd2 : chiNegOne h2u ϖ ^ (-e 2 - 1) *
        q ^ ((-e 2 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 (-e 2 - 1) =
      chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
        chiUnit h2u ϖ (α 2) * C := by
    have hpow : q ^ ((-e 2 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2)
        = C := by rw [cpow_XH hq0 s hX hH (-(e 2 + 1)) (e 0 + e 1 - 1) (by push_cast; ring),
      neg_neg, zpow_sub_one₀ hH0, zpow_add₀ hH0]
    by_cases he12_ev : Even (e 1 + e 2)
    · have ⟨t, ht⟩ := he12_ev; have hO : Odd (e 0 - (-e 2 - 1)) := ⟨r + t - e 1, by omega⟩
      rw [xi_m1_pair _ _ _ _ _ _ (by rw [oddNegIndexSet_three_two_bot_even e hev (by omega)
            (by omega), ite_eq_left_iff.mpr (fun hn ↦ absurd hO hn)]),
        zpow_even_sub hchi2 (b := e 0 + 1) ⟨-(r + t - e 1 + 1), by omega⟩, hpow,
        zpow_odd_eq_self (chiUnit_sq h2u ϖ (α 0 * α 1)) ⟨t, by omega⟩, chiUnit_mul]
      linear_combination (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 0) *
        chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) * C) * hchi2
    · have ⟨t, ht⟩ := Int.not_even_iff_odd.mp he12_ev
      have hE : ¬ Odd (e 0 - (-e 2 - 1)) := Int.not_odd_iff_even.mpr ⟨r + t - e 1 + 1, by omega⟩
      rw [xi_m1_empty _ _ _ _ _ _ (by rw [oddNegIndexSet_three_two_bot_even e hev (by omega)
            (by omega), ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]),
        zpow_odd_sub hchi2 (b := e 0 + 1) ⟨-(r + t - e 1 + 2), by omega⟩, hpow,
        zpow_even_eq_one (chiUnit_sq h2u ϖ (α 0 * α 1)) ⟨t + 1, by omega⟩, mul_one]
      linear_combination chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 2) * C * hchi2
  have htop := d2_top_filter_mul hq0 e he01 s; dsimp only at htop
  simp only [hev, ↓reduceIte] at htop
  rw [explicitSiegelSeriesChi_three_two_split h2u hψ ϖ α e he0 he01 he12 s, hbot_zero, add_zero,
    hbd1, hbd2]
  set Ttop := ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter
    (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)), (q ^ (s - 1 / 2)) ^ lam
  have htop' : (1 - q ^ (-2 * s + 1)) * Ttop =
      X ^ (e 0 + 1) * (H ^ e 0 * H) - X ^ (e 1 + 1) * (H ^ e 1 * H) := by
    rw [htop, cpow_XH hq0 s hX hH (-(e 0 + 1)) (e 0 + 1) (by push_cast; ring),
      cpow_XH hq0 s hX hH (-(e 1 + 1)) (e 1 + 1) (by push_cast; ring), neg_neg, neg_neg,
      zpow_add_one₀ hH0, zpow_add_one₀ hH0]
  have hT (c T : ℂ) : (1 - q ^ (-2 * s + 1)) * (c * T) = c * ((1 - q ^ (-2 * s + 1)) * T) :=
    by ring
  rw [mul_left_comm (1 - q ^ (-2 * s + 1)) (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ)]
  conv_lhs => simp only [mul_add]
  rw [hT _ Ttop, htop', hq_e0, hq_bd0, hq_rhs0, hq_2sm, hq_2sp, hq_e10, hq_e20, hq_m2, hq_m1, ← hH2]
  simp only [C, zpow_sub₀ hX0, zpow_sub₀ hH0, zpow_add₀ hX0, zpow_add₀ hH0, hH2e0, zpow_neg,
    zpow_ofNat]; field_simp [hX0, hH0, zpow_ne_zero _ hX0, zpow_ne_zero _ hH0]; ring

/-- **Theorem 6.3 ($d = 2$, $e_0 + e_1$ even):** explicit evaluation of
$\mathrm{Wh}_{3, 2}(B, s)^\chi = S_{3, 2}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_two {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) - (1 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 0)) * q * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s + 1)))) := by
  dsimp only
  have hmul := explicitSiegelSeriesChi_three_even_two_mul h2u hψ ϖ α e he0 he01 he12 hev s
  dsimp only at hmul; rw [inv_mul_eq_div, eq_div_iff hqp]; linear_combination hmul

private lemma d2_odd_bot_split {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he01 : e 0 ≤ e 1) (hodd : Odd (e 0 + e 1)) {X H : ℂ} (s : ℂ)
    (hX : X = (Nat.card 𝓀[F] : ℂ) ^ (-s)) (hH : H = (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (∑ lam ∈ Finset.Icc (-e 2) (-e 1 - 1), chiNegOne h2u ϖ ^ lam *
      q ^ ((lam : ℂ) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 lam) =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - q⁻¹) * (H ^ e 0 * H ^ e 1) *
        ∑ lam ∈ (Finset.Icc (-e 2) (-e 1 - 1)).filter (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)),
          (q ^ s) ^ lam +
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (-(α 1)) * (1 - q⁻¹) * (H ^ e 0 * H ^ e 1) *
        ∑ lam ∈ (Finset.Icc (-e 2) (-e 1 - 1)).filter (fun lam ↦ (2 : ℤ) ∣ (lam - e 0)),
          (q ^ s) ^ lam := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hH0 : H ≠ 0 := by rw [hH]; exact cpow_half_ne_zero hq0
  have hchi2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hchi_a0 : chiNegOne h2u ϖ ^ (e 0 + 1) * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 0 := by
    rw [zpow_add_one₀ (chiNegOne_ne_zero h2u ϖ)]; linear_combination chiNegOne h2u ϖ ^ e 0 * hchi2
  have h01 : q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) = H ^ e 0 * H ^ e 1 := by
    rw [cpow_XH hq0 s hX hH 0 (e 0 + e 1) (by push_cast; ring), neg_zero, zpow_zero, one_mul,
      zpow_add₀ hH0]
  rw [← h01, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-e 2) (-e 1 - 1))
      (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)), Finset.mul_sum, Finset.mul_sum]
  simp only [not_not]; congr 1 <;> refine Finset.sum_congr rfl fun lam hl ↦ ?_ <;>
    rcases Finset.mem_filter.mp hl with ⟨hm, hp⟩ <;> have := Finset.mem_Icc.mp hm <;>
    rw [show q ^ ((lam : ℂ) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) =
      q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * q ^ ((lam : ℂ) * s) by
        rw [← Complex.cpow_add _ _ hq0]; congr 1; ring]
  · have hodd0 : Odd (e 0 - lam) := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr (by omega))
    have ⟨m, _⟩ := hodd0
    have hB0 : oddNegIndexSet e 2 lam = {0} := by
      rw [oddNegIndexSet_three_two_bot_odd e hodd (by omega) (by omega)]
      exact ite_eq_left_iff.mpr (fun hn ↦ absurd hodd0 hn)
    rw [xi_nonneg_singleton _ _ _ _ _ _ 0 lam (by omega) hB0,
      zpow_even_sub hchi2 (b := e 0 + 1) ⟨-m - 1, by omega⟩, ← Complex.cpow_int_mul]
    linear_combination (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * q ^ ((lam : ℂ) * s) *
      chiUnit h2u ϖ (α 0) * (1 - q⁻¹)) * hchi_a0
  · have hn0 : ¬ Odd (e 0 - lam) := Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (by omega))
    have hB1 : oddNegIndexSet e 2 lam = {1} := by
      rw [oddNegIndexSet_three_two_bot_odd e hodd (by omega) (by omega)]
      exact ite_eq_right_iff.mpr (fun hp' ↦ absurd hp' hn0)
    rw [xi_nonneg_singleton _ _ _ _ _ _ 1 lam (by omega) hB1,
      zpow_even_sub hchi2 (even_iff_two_dvd.mpr hp), ← Complex.cpow_int_mul, chiUnit_neg]; ring

/-- Cleared-denominator form of Theorem 6.3 ($d = 2$, $e_0 + e_1$ odd):
$(1 - q^{-2s}) (1 - q^{-2s+1}) \mathrm{Wh}_{3, 2}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_two_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ e 0 *
        q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ)) *
        (chiUnit h2u ϖ (-(α 1)) *
            q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
            (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) +
          chiUnit h2u ϖ (α 0) * q ^ (1 / 2 : ℂ) * (1 - q ^ (-2 * s - 1)) *
            ((1 - q ^ (-2 * s)) -
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s +
                ((e 1 : ℂ) - (e 0 : ℂ) + 1) / 2) * (1 - q⁻¹)) -
          chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1))) := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  rcases d2_q_to_XH hq0 s hX hH (e 0) (e 1) (e 2) with ⟨⟨hX0, hH0, _, hqinv, hq_m2, hq_m1, hH2e0⟩,
    ⟨hq_e0, hq_bd0, _, hq_rhs0⟩, ⟨hq_2s, hq_2sm, hq_2sp⟩, ⟨hq_e10, _, hq_e21, hq_e10p, hq_e20p⟩⟩
  set a0 := chiUnit h2u ϖ (α 0); set a1 := chiUnit h2u ϖ (-(α 1))
  have ha0_sq := chiUnit_sq h2u ϖ (α 0); have ha1_sq := chiUnit_sq h2u ϖ (-(α 1))
  have ha1_def : a1 = chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) := chiUnit_neg h2u ϖ (α 1)
  have hchi2 := chiNegOne_sq h2u ϖ
  have hchi_a0 : chiNegOne h2u ϖ ^ (e 0 + 1) * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 0 := by
    rw [zpow_add_one₀ (chiNegOne_ne_zero h2u ϖ)]; linear_combination chiNegOne h2u ϖ ^ e 0 * hchi2
  have hneg_a0 : chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-(α 0)) =
      chiNegOne h2u ϖ ^ e 0 * a0 := by rw [chiUnit_neg]; linear_combination a0 * hchi_a0
  have heta : chiUnit h2u ϖ (-(α 0 * α 1)) = a0 * a1 := by
    dsimp [a0, a1]; rw [chiUnit_neg, chiUnit_neg, chiUnit_mul]; ring
  have ⟨r, hr⟩ := hodd
  have hev1 : ¬ Odd (e 0 - (-e 1 - 1)) := Int.not_odd_iff_even.mpr ⟨r + 1, by omega⟩
  have hB1 : oddNegIndexSet e 1 (-e 1 - 1) = ∅ := by
    rw [oddNegIndexSet_three_top e 1 (by decide) (fun _ ↦ by omega) (fun h ↦ by cases h) he12]
    exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hev1)
  have hbd1 : chiNegOne h2u ϖ ^ (-e 1 - 1) *
        q ^ ((-e 1 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      chiNegOne h2u ϖ ^ e 0 * a1 * (X ^ (e 1 + 1) * (H ^ e 0 * H ^ e 1)) := by
    rw [xi_m1_empty _ _ _ _ _ _ hB1, zpow_even_sub hchi2 (b := e 0) ⟨-(r + 1), by omega⟩,
      cpow_XH hq0 s hX hH (-(e 1 + 1)) (e 0 + e 1) (by push_cast; ring), neg_neg, zpow_add₀ hH0,
      ha1_def]; ring
  have htop := d2_top_filter_mul hq0 e he01 s; dsimp only at htop
  simp only [Int.not_even_iff_odd.mpr hodd, ↓reduceIte] at htop
  rw [explicitSiegelSeriesChi_three_two_split h2u hψ ϖ α e he0 he01 he12 s, hneg_a0, hbd1,
    d2_odd_bot_split h2u ϖ α e he01 hodd s hX hH]
  set Ttop := ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter
    (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)), (q ^ (s - 1 / 2)) ^ lam
  set Tbot_odd := ∑ lam ∈ (Finset.Icc (-e 2) (-e 1 - 1)).filter
    (fun lam ↦ ¬ (2 : ℤ) ∣ (lam - e 0)), (q ^ s) ^ lam
  set Tbot_ev := ∑ lam ∈ (Finset.Icc (-e 2) (-e 1 - 1)).filter
    (fun lam ↦ (2 : ℤ) ∣ (lam - e 0)), (q ^ s) ^ lam
  have htop' : (1 - q ^ (-2 * s + 1)) * Ttop =
      X ^ (e 0 + 1) * (H ^ e 0 * H) - X ^ (e 1 + 2) * (H ^ e 1 * H ^ 2) := by
    rw [htop, cpow_XH hq0 s hX hH (-(e 0 + 1)) (e 0 + 1) (by push_cast; ring),
      cpow_XH hq0 s hX hH (-(e 1 + 2)) (e 1 + 2) (by push_cast; ring), neg_neg, neg_neg,
      zpow_add_one₀ hH0, zpow_add₀ hH0, zpow_ofNat]
  set C2 := X ^ (e 2 + 1) * (H ^ e 0 * H ^ e 1 * H ^ (-2 : ℤ))
  have h_bd2_pow : q ^ ((-e 2 - 1 : ℂ) * (s - 1) +
      ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2) * q ^ (-(1 : ℂ) / 2) = C2 := by
    rw [← Complex.cpow_add _ _ hq0, cpow_XH hq0 s hX hH (-(e 2 + 1)) (e 0 + e 1 - 2)
      (by push_cast; ring), neg_neg, sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0]
  have hbot_eval := d2_bot_mul_eval hq0 s hX (e 0) (e 1) (e 2) he12 hodd; dsimp only at hbot_eval
  set D : ℂ := (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1))
  have hD1 (c T : ℂ) : D * (c * T) = (1 - q ^ (-2 * s)) * c * ((1 - q ^ (-2 * s + 1)) * T) :=
    by dsimp [D]; ring
  have hD2 (c T : ℂ) : D * (c * T) = (1 - q ^ (-2 * s + 1)) * c * ((1 - q ^ (-2 * s)) * T) :=
    by dsimp [D]; ring
  have hbd2 : chiNegOne h2u ϖ ^ (-e 2 - 1) *
        q ^ ((-e 2 - 1 : ℂ) * (s - 1) + ((e 0 : ℂ) + (e 1 : ℂ) - 2 * (e 2 : ℂ) - 3) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 2 (-e 2 - 1) =
      if Even (e 1 + e 2) then -(chiNegOne h2u ϖ ^ e 0 * a1 * C2)
      else -(chiNegOne h2u ϖ ^ e 0 * a0 * C2) := by
    by_cases he12_ev : Even (e 1 + e 2)
    · have ⟨t, ht⟩ := he12_ev
      have hn0 : ¬ Odd (e 0 - (-e 2 - 1)) := Int.not_odd_iff_even.mpr ⟨r + t - e 1 + 1, by omega⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd he12_ev hn), xi_m1_singleton _ _ _ _ _ _ 1 (by
          rw [oddNegIndexSet_three_two_bot_odd e hodd (by omega) (by omega)]
          exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hn0)),
        zpow_even_sub hchi2 (b := e 0) ⟨-(r + t - e 1 + 1), by omega⟩, ha1_def]
      linear_combination -(chiNegOne h2u ϖ ^ e 0 * (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1))) *
        h_bd2_pow
    · have ⟨t, ht⟩ := Int.not_even_iff_odd.mp he12_ev
      have hO : Odd (e 0 - (-e 2 - 1)) := ⟨r + t - e 1 + 1, by omega⟩
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp he12_ev), xi_m1_singleton _ _ _ _ _ _ 0 (by
          rw [oddNegIndexSet_three_two_bot_odd e hodd (by omega) (by omega)]
          exact ite_eq_left_iff.mpr (fun hn ↦ absurd hO hn)),
        zpow_even_sub hchi2 (b := e 0 + 1) ⟨-(r + t - e 1 + 2), by omega⟩]
      linear_combination -(chiNegOne h2u ϖ ^ (e 0 + 1) * (a0 * chiNegOne h2u ϖ)) * h_bd2_pow -
        C2 * (a0 * hchi_a0)
  rw [hbd2, mul_left_comm D (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ)]
  conv_lhs => simp only [mul_add]
  rw [hD1 _ Ttop, hD2 _ Tbot_odd, hD2 _ Tbot_ev, htop', hbot_eval.1, hbot_eval.2, ← hH]
  dsimp only [D]; rw [hq_e0, hq_bd0, hq_rhs0, hq_2s, hq_2sm, hq_2sp, hq_e10, hq_e21, hq_e10p,
    hq_e20p, hq_m2, hq_m1, hqinv, heta]
  have heta_sq : (a0 * a1) ^ 2 = 1 := by rw [← heta]; exact chiUnit_sq _ _ _
  have ha1_elim (A B C F2 : ℂ) :
      a1 * A * B * C * (1 - a0 * a1 * F2) = (a1 - a0 * F2) * (A * B * C) := by
    linear_combination -A * B * C * F2 * (a0 * ha1_sq)
  have ha0_elim : a0 * (a0 * a1) = a1 := by linear_combination a1 * ha0_sq
  by_cases he12_ev : Even (e 1 + e 2) <;>
    [simp only [he12_ev, ↓reduceIte, zpow_even_eq_one heta_sq he12_ev];
     (simp only [he12_ev, ↓reduceIte,
        zpow_odd_eq_self heta_sq (Int.not_even_iff_odd.mp he12_ev)]; rw [ha1_elim, ha0_elim])] <;>
    (simp only [C2, zpow_sub₀ hX0, zpow_sub₀ hH0, zpow_add₀ hX0, zpow_add₀ hH0, hH2e0, zpow_neg,
       zpow_ofNat]; field_simp [hX0, hH0, zpow_ne_zero _ hX0, zpow_ne_zero _ hH0]; ring)

/-- **Theorem 6.3 ($d = 2$, $e_0 + e_1$ odd):** explicit evaluation of
$\mathrm{Wh}_{3, 2}(B, s)^\chi = S_{3, 2}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_two {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 2 α e (s + 2) =
      (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ e 0 *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) +
            chiUnit h2u ϖ (α 0) * q ^ (1 / 2 : ℂ) * (1 - q ^ (-2 * s - 1)) *
              ((1 - q ^ (-2 * s)) -
                q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s +
                  ((e 1 : ℂ) - (e 0 : ℂ) + 1) / 2) * (1 - q⁻¹)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)))) := by
  dsimp only
  have hmul := explicitSiegelSeriesChi_three_odd_two_mul h2u hψ ϖ α e he0 he01 he12 hodd s
  dsimp only at hmul
  rw [mul_assoc ((1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s))⁻¹), inv_mul_eq_div, inv_mul_eq_div,
    eq_div_iff hq0, mul_comm _ (1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s)), eq_div_iff hqp]
  linear_combination hmul

end DegreeThreeTwoMain

end Papers.arxiv_2302_04429

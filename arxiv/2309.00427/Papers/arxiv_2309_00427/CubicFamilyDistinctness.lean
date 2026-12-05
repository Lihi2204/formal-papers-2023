module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Meghali Garg, "Infinite
   families of solutions for $A^3 + B^3 = C^3 + D^3$ and $A^4 + B^4 + C^4 + D^4 + E^4 = F^4$ in
   the spirit of Ramanujan", arXiv:2309.00427 (2023-09-01), https://arxiv.org/abs/2309.00427.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_00427.NegNineCubicFamily
public import Papers.arxiv_2309_00427.TwoSixCubicFamily

/-!
# Pairwise Distinctness of the Cubic Solution Families

This module proves that the four positive-index integer cubic solution families (Ramanujan's
lost-notebook family, the Fibonacci family, the $(-9)^n$ family, and the $2 \cdot 6^n$ family)
and the three negative-index rational cubic solution families are pairwise distinct as sets of
solution $4$-tuples from Archit Agarwal and Meghali Garg (`arXiv:2309.00427`).

## Main declarations

* `Papers.arxiv_2309_00427.cubic_families_c_ranges_distinct`: pairwise distinctness of the
  third-component value sets (`ramanujanCubicC`, `fibCubicC`, `negNineCubicC`, `twoSixCubicC`).
* `Papers.arxiv_2309_00427.cubic_families_solution_ranges_distinct`: pairwise distinctness of the
  four positive-index $4$-tuple integer solution families for $A^3 + B^3 = C^3 + D^3$.
* `Papers.arxiv_2309_00427.cubic_neg_families_solution_ranges_distinct`: pairwise distinctness of
  the three negative-index $4$-tuple rational solution families.

## Source correspondence

* Cross-family distinctness remark:
  `Papers.arxiv_2309_00427.cubic_families_c_ranges_distinct`,
  `Papers.arxiv_2309_00427.cubic_families_solution_ranges_distinct`,
  `Papers.arxiv_2309_00427.cubic_neg_families_solution_ranges_distinct`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_00427

private lemma cfd_not_mem_range_of_strictMono_lt_zero {g : ℕ → ℤ} (hg : StrictMono g) {y : ℤ}
    (hy : y < g 0) : y ∉ Set.range g := by
  rintro ⟨n, rfl⟩; exact absurd (hg.monotone (Nat.zero_le n)) (not_le.mpr hy)

private lemma cfd_not_mem_range_of_strictMono_between {g : ℕ → ℤ} (hg : StrictMono g) {y : ℤ}
    (h0 : g 0 < y) (h1 : y < g 1) : y ∉ Set.range g := by
  rintro ⟨n, rfl⟩
  cases n with
  | zero => exact lt_irrefl _ h0
  | succ k => exact absurd (hg.monotone (Nat.succ_le_succ (Nat.zero_le k))) (not_le.mpr h1)

private lemma cfd_range_ne_of_proj_range_ne {α β : Type*} (π : α → β) {f g : ℕ → α}
    (h : Set.range (π ∘ f) ≠ Set.range (π ∘ g)) : Set.range f ≠ Set.range g :=
  fun heq ↦ h (by rw [Set.range_comp, Set.range_comp, heq])

/-- The third-component value sets of the four positive-index cubic families
(`ramanujanCubicC`, `fibCubicC`, `negNineCubicC`, `twoSixCubicC`) are pairwise distinct. -/
theorem cubic_families_c_ranges_distinct :
    Set.range ramanujanCubicC ≠ Set.range fibCubicC ∧
    Set.range ramanujanCubicC ≠ Set.range negNineCubicC ∧
    Set.range ramanujanCubicC ≠ Set.range twoSixCubicC ∧
    Set.range fibCubicC ≠ Set.range negNineCubicC ∧
    Set.range fibCubicC ≠ Set.range twoSixCubicC ∧
    Set.range negNineCubicC ≠ Set.range twoSixCubicC := by
  have h12_not_ram : (12 : ℤ) ∉ Set.range ramanujanCubicC :=
    cfd_not_mem_range_of_strictMono_between ramanujanCubicC_strictMono (by simp) (by simp)
  have h138_not_ram : (138 : ℤ) ∉ Set.range ramanujanCubicC :=
    cfd_not_mem_range_of_strictMono_between ramanujanCubicC_strictMono (by simp) (by simp)
  have h12_not_neg9 : (12 : ℤ) ∉ Set.range negNineCubicC :=
    cfd_not_mem_range_of_strictMono_between negNineCubicC_strictMono (by simp) (by simp)
  have h1_not_ram : (1 : ℤ) ∉ Set.range ramanujanCubicC :=
    cfd_not_mem_range_of_strictMono_lt_zero ramanujanCubicC_strictMono (by simp)
  have h1_not_fib : (1 : ℤ) ∉ Set.range fibCubicC :=
    cfd_not_mem_range_of_strictMono_lt_zero fibCubicC_strictMono (by simp)
  have h1_not_neg9 : (1 : ℤ) ∉ Set.range negNineCubicC :=
    cfd_not_mem_range_of_strictMono_lt_zero negNineCubicC_strictMono (by simp)
  exact ⟨
    fun h ↦ h12_not_ram (h ▸ ⟨1, by simp⟩),
    fun h ↦ h138_not_ram (h ▸ ⟨1, by simp⟩),
    fun h ↦ h1_not_ram (h ▸ ⟨0, by simp⟩),
    fun h ↦ h12_not_neg9 (h.symm ▸ ⟨1, by simp⟩),
    fun h ↦ h1_not_fib (h ▸ ⟨0, by simp⟩),
    fun h ↦ h1_not_neg9 (h ▸ ⟨0, by simp⟩)⟩

/-- The four positive-index $4$-tuple cubic solution families are pairwise distinct as sets of
integer $4$-tuples. -/
theorem cubic_families_solution_ranges_distinct :
    (Set.range fun n ↦ (ramanujanCubicA n, ramanujanCubicB n,
        ramanujanCubicC n, (-1 : ℤ) ^ n)) ≠
      (Set.range fun n ↦ (fibCubicA n, fibCubicB n, fibCubicC n, fibCubicD n)) ∧
    (Set.range fun n ↦ (ramanujanCubicA n, ramanujanCubicB n,
        ramanujanCubicC n, (-1 : ℤ) ^ n)) ≠
      (Set.range fun n ↦ (negNineCubicA n, negNineCubicB n,
        negNineCubicC n, (-9 : ℤ) ^ n)) ∧
    (Set.range fun n ↦ (ramanujanCubicA n, ramanujanCubicB n,
        ramanujanCubicC n, (-1 : ℤ) ^ n)) ≠
      (Set.range fun n ↦ (twoSixCubicA n, twoSixCubicB n,
        twoSixCubicC n, 2 * (6 : ℤ) ^ n)) ∧
    (Set.range fun n ↦ (fibCubicA n, fibCubicB n, fibCubicC n, fibCubicD n)) ≠
      (Set.range fun n ↦ (negNineCubicA n, negNineCubicB n,
        negNineCubicC n, (-9 : ℤ) ^ n)) ∧
    (Set.range fun n ↦ (fibCubicA n, fibCubicB n, fibCubicC n, fibCubicD n)) ≠
      (Set.range fun n ↦ (twoSixCubicA n, twoSixCubicB n,
        twoSixCubicC n, 2 * (6 : ℤ) ^ n)) ∧
    (Set.range fun n ↦ (negNineCubicA n, negNineCubicB n,
        negNineCubicC n, (-9 : ℤ) ^ n)) ≠
      (Set.range fun n ↦ (twoSixCubicA n, twoSixCubicB n,
        twoSixCubicC n, 2 * (6 : ℤ) ^ n)) := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := cubic_families_c_ranges_distinct
  exact ⟨
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h12,
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h13,
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h14,
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h23,
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h24,
    cfd_range_ne_of_proj_range_ne (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.1) h34⟩

/-- The three negative-index rational $4$-tuple cubic solution families (from Ramanujan's
identity, the $(-9)^n$ family, and the $2 \cdot 6^n$ family) are pairwise distinct. -/
theorem cubic_neg_families_solution_ranges_distinct :
    (Set.range fun n ↦ ((ramanujanCubicAlpha n : ℚ), (ramanujanCubicBeta n : ℚ),
        (ramanujanCubicGamma n : ℚ), (-1 : ℚ) ^ n)) ≠
      (Set.range fun n ↦ (negNineCubicAlpha n, negNineCubicBeta n,
        negNineCubicGamma n, (-1 / 9 : ℚ) ^ (n + 1))) ∧
    (Set.range fun n ↦ ((ramanujanCubicAlpha n : ℚ), (ramanujanCubicBeta n : ℚ),
        (ramanujanCubicGamma n : ℚ), (-1 : ℚ) ^ n)) ≠
      (Set.range fun n ↦ (twoSixCubicAlpha n, twoSixCubicBeta n,
        twoSixCubicGamma n, 2 / (6 : ℚ) ^ (n + 1))) ∧
    (Set.range fun n ↦ (negNineCubicAlpha n, negNineCubicBeta n,
        negNineCubicGamma n, (-1 / 9 : ℚ) ^ (n + 1))) ≠
      (Set.range fun n ↦ (twoSixCubicAlpha n, twoSixCubicBeta n,
        twoSixCubicGamma n, 2 / (6 : ℚ) ^ (n + 1))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (((ramanujanCubicAlpha 0 : ℚ), (ramanujanCubicBeta 0 : ℚ),
        (ramanujanCubicGamma 0 : ℚ), (-1 : ℚ) ^ 0)) ∈
        Set.range fun n ↦ (negNineCubicAlpha n, negNineCubicBeta n,
          negNineCubicGamma n, (-1 / 9 : ℚ) ^ (n + 1)) := h ▸ ⟨0, rfl⟩
    rcases hmem with ⟨n, hn⟩
    have h4 := congrArg (fun t : ℚ × ℚ × ℚ × ℚ ↦ t.2.2.2) hn
    dsimp only at h4
    have hlt : |(-1 / 9 : ℚ) ^ (n + 1)| < 1 := by
      rw [abs_pow, show |(-1 / 9 : ℚ)| = 1 / 9 by norm_num]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    rw [h4] at hlt; norm_num at hlt
  · have hmem : (((ramanujanCubicAlpha 0 : ℚ), (ramanujanCubicBeta 0 : ℚ),
        (ramanujanCubicGamma 0 : ℚ), (-1 : ℚ) ^ 0)) ∈
        Set.range fun n ↦ (twoSixCubicAlpha n, twoSixCubicBeta n,
          twoSixCubicGamma n, 2 / (6 : ℚ) ^ (n + 1)) := h ▸ ⟨0, rfl⟩
    rcases hmem with ⟨n, hn⟩
    have h4 := congrArg (fun t : ℚ × ℚ × ℚ × ℚ ↦ t.2.2.2) hn
    dsimp only at h4
    have hlt : (2 / (6 : ℚ) ^ (n + 1)) < 1 := by
      have hp : (6 : ℚ) ≤ (6 : ℚ) ^ (n + 1) :=
        le_self_pow₀ (by norm_num : (1 : ℚ) ≤ 6) (Nat.succ_ne_zero n)
      rw [div_lt_one (by positivity)]; linarith
    rw [h4] at hlt; norm_num at hlt
  · have hmem : (negNineCubicAlpha 0, negNineCubicBeta 0,
        negNineCubicGamma 0, (-1 / 9 : ℚ) ^ (0 + 1)) ∈
        Set.range fun n ↦ (twoSixCubicAlpha n, twoSixCubicBeta n,
          twoSixCubicGamma n, 2 / (6 : ℚ) ^ (n + 1)) := h ▸ ⟨0, rfl⟩
    rcases hmem with ⟨n, hn⟩
    have h4 := congrArg (fun t : ℚ × ℚ × ℚ × ℚ ↦ t.2.2.2) hn
    dsimp only at h4
    have hpos : (0 : ℚ) < 2 / (6 : ℚ) ^ (n + 1) := by positivity
    rw [h4] at hpos; norm_num at hpos

end Papers.arxiv_2309_00427

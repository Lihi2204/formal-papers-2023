module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Intersection theorems
   for uniform subfamilies of hereditary families", arXiv:2311.02246,
   https://arxiv.org/abs/2311.02246. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02246.ComplexSpread
public import Papers.arxiv_2311_02246.TaoSpread

/-!
# Spread Approximation and Main Intersection Stability for Hereditary Families

This module formalizes under standard Lean axioms the $(r_0, t)$-spread approximation theorem and
the main extremal $t$-intersection and quantitative stability theorems for $k$-uniform layers of
hereditary set families from Andrey Kupavskii, *Intersection theorems for uniform subfamilies of
hereditary families* (`arXiv:2311.02246v1`).

Specifically, we establish:
1. **$(n / k, k)$-spreadness of uniform layers**: `isRQSpread_uniformLayer` bridges the local LYM
   iterated link-star bound for a hereditary family $\mathcal{C}$ of rank at least $n$ to
   `IsRQSpread ((n : ℝ) / (k : ℝ)) k (uniformLayer 𝒞 k)`.
2. **Kupavskii–Zakharov $(r_0, t)$-spread approximation**: `kupavskii_zakharov_spread_approx`
   extracts via iterative maximal heavy-core peeling a $t$-intersecting core family $\mathcal{S}$
   of sets of cardinality at most $q$, $r$-spread link witnesses $\mathcal{F}_B \subseteq
   \mathcal{F}$ for each $B \in \mathcal{S}$, and a remainder $\mathcal{F}' \subseteq \mathcal{F}$
   bounded by $r^{q + 1} r_0^{t - q - 1} |\mathcal{A}(T)|$ for some $t$-element subset $T$.
3. **Minimum distance to a $t$-star**: `minStarDist` measures $\min_{|T| = t} |\mathcal{F} \setminus
   \mathcal{C}^{(k)}[T]|$, accompanied by infimum characterizations and
   `linkAt_sdiff_uniformLayer_eq_empty`.
4. **Main intersection and quantitative stability theorems**: `kupavskii_hereditary_stability`,
   `kupavskii_hereditary_intersecting`, and the `Fin N` specialization
   `kupavskii_hereditary_theorem_fin` prove the quantitative stability bound and the extremal
   $t$-star bound under $n \ge 2^{13} k \log_2(2k)$ and $n \ge 2^{19} t k \log_2^2(n / k)$, together
   with a joint intended-domain witness `exists_intended_domain_kupavskii_theorem` on a non-boolean
   two-facet simplicial complex and a non-star uniform intersecting family.

## Main declarations

- `Papers.arxiv_2311_02246.isRQSpread_uniformLayer`
- `Papers.arxiv_2311_02246.kupavskii_zakharov_spread_approx`
- `Papers.arxiv_2311_02246.minStarDist`,
  `Papers.arxiv_2311_02246.minStarDist_def`,
  `Papers.arxiv_2311_02246.minStarDist_eq_inf'`,
  `Papers.arxiv_2311_02246.minStarDist_le_card_sdiff`,
  `Papers.arxiv_2311_02246.exists_card_sdiff_eq_minStarDist`,
  `Papers.arxiv_2311_02246.linkAt_sdiff_uniformLayer_eq_empty`
- `Papers.arxiv_2311_02246.kupavskii_hereditary_stability`,
  `Papers.arxiv_2311_02246.kupavskii_hereditary_intersecting`,
  `Papers.arxiv_2311_02246.kupavskii_hereditary_theorem_fin`
- `Papers.arxiv_2311_02246.exists_intended_domain_kupavskii_theorem`

## Source correspondence

From `main.tex` (`arXiv:2311.02246v1`):
- Section 3, `\label{lemspread}` (lines 150–166): `isRQSpread_uniformLayer`.
- Section 2, `\label{thmkz}` (lines 108–145): `kupavskii_zakharov_spread_approx`.
- Section 1, `\label{thm1}` (lines 80–83) and Section 3, proof of `\label{thm1}` (lines 206–248):
  `minStarDist`, `kupavskii_hereditary_stability`, `kupavskii_hereditary_intersecting`,
  `kupavskii_hereditary_theorem_fin`, `exists_intended_domain_kupavskii_theorem`.

## Formalization Notes

1. In `\label{thm1}` (`main.tex` lines 81–82), the distance parameter is printed as
   $m = \min_{T \in \binom{[N]}{t}} |\mathcal{F}(T) \setminus \mathcal{C}^{(k)}(T)|$. Because
   $\mathcal{F} \subseteq \mathcal{C}^{(k)}$ implies $\mathcal{F}(T) \subseteq \mathcal{C}^{(k)}(T)$
   for every $T$, the link difference $\mathcal{F}(T) \setminus \mathcal{C}^{(k)}(T)$ is identically
   empty (`linkAt_sdiff_uniformLayer_eq_empty`). In the proof (`main.tex` lines 227 and 247), the
   author explicitly sets $\mathcal{F}'' = \mathcal{F} \setminus \mathcal{C}^{(k)}[T]$ and bounds
   $m = |\mathcal{F}''|$, matching the star-complement distance $\min_{|T| = t} |\mathcal{F}
   \setminus \mathcal{C}^{(k)}[T]|$ formalized by `minStarDist`.
2. Requiring $\mathcal{C}$ to be nonempty in `\label{thm1}` (and $t \le |V|$ in `\label{thmkz}` for
   the empty-remainder case) rules out the vacuous empty complex on a ground set of size smaller
   than $t$, where no $t$-element subset $T$ exists (`exists_counterexample_empty_complex_lt_t`).
-/

@[expose] public section
noncomputable section

open scoped Finset

namespace Papers.arxiv_2311_02246

/-! ### 1. `(n / k, k)`-Spreadness of Uniform Layers -/

/-- For any hereditary family `𝒞` of rank at least `n` and `1 ≤ k ≤ n`, the `k`-uniform layer
`uniformLayer 𝒞 k` is `((n : ℝ) / (k : ℝ), k)`-spread. -/
theorem isRQSpread_uniformLayer {α : Type*} [DecidableEq α] {n k : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsRQSpread ((n : ℝ) / (k : ℝ)) k (uniformLayer 𝒞 k) := by
  have hr : 0 < (n : ℝ) / (k : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show 0 < k by omega))
  exact isRQSpread_iff.mpr ⟨hr, fun S hSk ↦
    isSpread_iff.mpr ⟨hr, card_starAt_linkAt_uniformLayer_le h𝒞 hk hkn hSk⟩⟩

/-! ### 2. Kupavskii–Zakharov `(r₀, t)`-Spread Approximation -/

private lemma linkAt_starAt_self {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) (B : Finset α) :
    (𝒜.starAt B).linkAt B = 𝒜.linkAt B := by
  ext P
  simp only [Finset.mem_linkAt, Finset.mem_starAt]
  exact ⟨fun ⟨hd, hm, _⟩ ↦ ⟨hd, hm⟩, fun ⟨hd, hm⟩ ↦ ⟨hd, hm, Finset.subset_union_right⟩⟩

private lemma exists_max_heavy_core_spread {α : Type*} [DecidableEq α]
    {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    ∃ B : Finset α,
      r⁻¹ ^ #B * (#ℱ : ℝ) ≤ (#(ℱ.starAt B) : ℝ) ∧
      (ℱ.starAt B).Nonempty ∧
      (ℱ.linkAt B).Nonempty ∧
      IsSpread r (ℱ.linkAt B) := by
  let U : Finset α := ℱ.biUnion id
  let 𝒟 : Finset (Finset α) :=
    U.powerset.filter fun X ↦ r⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ)
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image 𝒟 Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), by simp⟩⟩
  have hBheavy : r⁻¹ ^ #B * (#ℱ : ℝ) ≤ (#(ℱ.starAt B) : ℝ) := (Finset.mem_filter.mp hBmem).2
  have hℱpos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱ.card_pos
  have hBstar_ne : (ℱ.starAt B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : r⁻¹ ^ #B * (#ℱ : ℝ) ≤ 0 := by simpa [hemp] using hBheavy
    have hpos : 0 < r⁻¹ ^ #B * (#ℱ : ℝ) := mul_pos (pow_pos (inv_pos.mpr hr) #B) hℱpos
    linarith
  have hBlink_ne : (ℱ.linkAt B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_linkAt]
    exact hBstar_ne.card_pos
  refine ⟨B, hBheavy, hBstar_ne, hBlink_ne, isSpread_iff.mpr ⟨hr, fun Y ↦ ?_⟩⟩
  by_cases hY : Y = ∅
  · subst hY; simp
  · by_cases hdisj : Disjoint B Y
    · have hlt : #B < #(B ∪ Y) := by
        rw [Finset.card_union_of_disjoint hdisj]
        exact Nat.lt_add_of_pos_right (Finset.nonempty_iff_ne_empty.mpr hY).card_pos
      have hle_BY : (#(ℱ.starAt (B ∪ Y)) : ℝ) ≤ r⁻¹ ^ #(B ∪ Y) * (#ℱ : ℝ) := by
        by_cases hsubU : B ∪ Y ⊆ U
        · have hnot : B ∪ Y ∉ 𝒟 := fun hm ↦ not_lt_of_ge (hBmax (B ∪ Y) hm) hlt
          simp only [𝒟, Finset.mem_filter, Finset.mem_powerset, hsubU, true_and, not_le] at hnot
          exact hnot.le
        · have hemp : ℱ.starAt (B ∪ Y) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
            hsubU ((Finset.mem_starAt.mp hA).2.trans fun _x hx ↦
              Finset.mem_biUnion.mpr ⟨A, (Finset.mem_starAt.mp hA).1, hx⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (Nat.cast_nonneg _)
      rw [Finset.card_starAt_linkAt_of_disjoint ℱ hdisj, Finset.card_linkAt]
      calc (#(ℱ.starAt (B ∪ Y)) : ℝ)
          ≤ r⁻¹ ^ #(B ∪ Y) * (#ℱ : ℝ) := hle_BY
        _ = r⁻¹ ^ #Y * (r⁻¹ ^ #B * (#ℱ : ℝ)) := by
            rw [Finset.card_union_of_disjoint hdisj, pow_add]; ring
        _ ≤ r⁻¹ ^ #Y * (#(ℱ.starAt B) : ℝ) :=
            mul_le_mul_of_nonneg_left hBheavy (pow_nonneg (inv_nonneg.mpr hr.le) #Y)
    · have hemp : (ℱ.linkAt B).starAt Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hdisj ((Finset.disjoint_of_mem_linkAt (Finset.mem_starAt.mp hP).1).symm.mono_right
          (Finset.mem_starAt.mp hP).2)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) #Y) (Nat.cast_nonneg _)

private lemma pow_mul_inv_pow_le_zpow {r r₀ : ℝ} {t q b : ℕ}
    (hr : 0 < r) (hrr₀ : r < r₀) (htq : t ≤ q) (hqb : q + 1 ≤ b) :
    r ^ b * r₀⁻¹ ^ (b - t) ≤ r ^ (q + 1) * r₀ ^ ((t : ℤ) - (q : ℤ) - 1) := by
  have hr₀ : 0 < r₀ := hr.trans hrr₀
  set d : ℕ := b - (q + 1)
  have hb_eq : b = (q + 1) + d := by omega
  have hbt_eq : b - t = (q + 1 - t) + d := by omega
  have hzpow : r₀⁻¹ ^ (q + 1 - t) = r₀ ^ ((t : ℤ) - (q : ℤ) - 1) := by
    have hexp : (t : ℤ) - (q : ℤ) - 1 = -(((q + 1 - t : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast, inv_pow]
  have hratio_le : (r * r₀⁻¹) ^ d ≤ 1 :=
    pow_le_one₀ (mul_nonneg hr.le (inv_nonneg.mpr hr₀.le))
      (by rw [← div_eq_mul_inv]; exact (div_le_one hr₀).mpr hrr₀.le)
  calc r ^ b * r₀⁻¹ ^ (b - t)
      = (r ^ (q + 1) * r₀⁻¹ ^ (q + 1 - t)) * (r * r₀⁻¹) ^ d := by
        rw [hbt_eq, hb_eq, pow_add, pow_add, mul_pow]; ring
    _ ≤ (r ^ (q + 1) * r₀⁻¹ ^ (q + 1 - t)) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = r ^ (q + 1) * r₀ ^ ((t : ℤ) - (q : ℤ) - 1) := by rw [mul_one, hzpow]

private lemma kz_peel_iter {α : Type*} [Fintype α] [DecidableEq α]
    {t q : ℕ} {r₀ r : ℝ} {𝒜 ℱ : Finset (Finset α)}
    (ht_card : t ≤ Fintype.card α) (htq : t ≤ q)
    (h𝒜_sp : IsRQSpread r₀ t 𝒜) (hℱ_sub : ℱ ⊆ 𝒜)
    (hr_pos : 0 < r) (hrr₀ : r < r₀) :
    ∀ (m : ℕ) (ℱc 𝒮 : Finset (Finset α)),
      #ℱc = m → ℱc ⊆ ℱ → (∀ B ∈ 𝒮, #B ≤ q) → ℱ \ ℱc ⊆ 𝒜.starUnion 𝒮 →
      (∀ B ∈ 𝒮, ∃ ℱ_B : Finset (Finset α),
        ℱ_B ⊆ ℱ ∧ (ℱ_B.linkAt B).Nonempty ∧ IsSpread r (ℱ_B.linkAt B)) →
      ∃ 𝒮' ℱ' : Finset (Finset α),
        (∀ B ∈ 𝒮', #B ≤ q) ∧
        ℱ' ⊆ ℱ ∧
        ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮' ∧
        (∀ B ∈ 𝒮', ∃ ℱ_B : Finset (Finset α),
          ℱ_B ⊆ ℱ ∧ (ℱ_B.linkAt B).Nonempty ∧ IsSpread r (ℱ_B.linkAt B)) ∧
        (∃ T : Finset α, #T = t ∧
          (#ℱ' : ℝ) ≤ r ^ (q + 1) * r₀ ^ ((t : ℤ) - (q : ℤ) - 1) * (#(𝒜.linkAt T) : ℝ)) := by
  have hr₀_pos : 0 < r₀ := (isRQSpread_iff.mp h𝒜_sp).1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ℱc 𝒮 hcard hℱc_sub h𝒮_le hcov hwit
    by_cases hemp : ℱc = ∅
    · subst hemp
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset α)) (by simpa using ht_card)
      refine ⟨𝒮, ∅, h𝒮_le, Finset.empty_subset ℱ, hcov, hwit, T, hT, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨B, hBheavy, hBstar_ne, hBlink_ne, hBlink_sp⟩ :=
        exists_max_heavy_core_spread hr_pos (Finset.nonempty_iff_ne_empty.mpr hemp)
      by_cases hBq : q + 1 ≤ #B
      · obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show t ≤ #B by omega)
        refine ⟨𝒮, ℱc, h𝒮_le, hℱc_sub, hcov, hwit, T, hT, ?_⟩
        have hstep1 : (#ℱc : ℝ) ≤ r ^ #B * (#(ℱc.starAt B) : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left hBheavy (pow_nonneg hr_pos.le #B)
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at hm1
        have hstep2 : (#(ℱc.starAt B) : ℝ) ≤ (#(𝒜.linkAt B) : ℝ) := by
          rw [Finset.card_linkAt]
          exact_mod_cast Finset.card_le_card (Finset.starAt_mono (hℱc_sub.trans hℱ_sub) B)
        have hstep3 : (#(𝒜.linkAt B) : ℝ) ≤ r₀⁻¹ ^ (#B - t) * (#(𝒜.linkAt T) : ℝ) := by
          simpa [hT] using h𝒜_sp.card_linkAt_le hTB hT.le
        calc (#ℱc : ℝ)
            ≤ r ^ #B * (#(ℱc.starAt B) : ℝ) := hstep1
          _ ≤ r ^ #B * (#(𝒜.linkAt B) : ℝ) :=
              mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hr_pos.le #B)
          _ ≤ r ^ #B * (r₀⁻¹ ^ (#B - t) * (#(𝒜.linkAt T) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep3 (pow_nonneg hr_pos.le #B)
          _ = (r ^ #B * r₀⁻¹ ^ (#B - t)) * (#(𝒜.linkAt T) : ℝ) := by ring
          _ ≤ (r ^ (q + 1) * r₀ ^ ((t : ℤ) - (q : ℤ) - 1)) * (#(𝒜.linkAt T) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (pow_mul_inv_pow_le_zpow hr_pos hrr₀ htq hBq) (Nat.cast_nonneg _)
      · have hlt : #(ℱc \ ℱc.starAt B) < m := by
          have hpos := hBstar_ne.card_pos
          have hle := Finset.card_starAt_le_card ℱc B
          rw [Finset.card_sdiff_of_subset (Finset.starAt_subset ℱc B)]
          omega
        refine ih _ hlt (ℱc \ ℱc.starAt B) (insert B 𝒮) rfl
          (Finset.sdiff_subset.trans hℱc_sub)
          (fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ by rw [h]; omega) (h𝒮_le S))
          (fun A hA ↦ by
            obtain ⟨hAℱ, hAnot⟩ := Finset.mem_sdiff.mp hA
            by_cases hAc : A ∈ ℱc
            · have hAstar : A ∈ ℱc.starAt B := by
                by_contra hns
                exact hAnot (Finset.mem_sdiff.mpr ⟨hAc, hns⟩)
              exact Finset.mem_starUnion.mpr
                ⟨hℱ_sub hAℱ, B, Finset.mem_insert_self B 𝒮, (Finset.mem_starAt.mp hAstar).2⟩
            · exact Finset.starUnion_mono_right 𝒜 (Finset.subset_insert B 𝒮)
                (hcov (Finset.mem_sdiff.mpr ⟨hAℱ, hAc⟩)))
          fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun hEq ↦ by
            rw [hEq]
            refine ⟨ℱc.starAt B, (Finset.starAt_subset ℱc B).trans hℱc_sub, ?_, ?_⟩
            · rwa [linkAt_starAt_self]
            · rwa [linkAt_starAt_self]) (hwit S)

private lemma avoidAt_half_isSpread {α : Type*} [DecidableEq α]
    {q : ℕ} {r : ℝ} {𝒢 : Finset (Finset α)} {C : Finset α}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_sp : IsSpread r 𝒢) (hC : #C ≤ q) (hqr : 2 * (q : ℝ) ≤ r) :
    (avoidAt 𝒢 C).Nonempty ∧ IsSpread (r / 2) (avoidAt 𝒢 C) := by
  obtain ⟨hr_pos, hsp⟩ := isSpread_iff.mp h𝒢_sp
  have hsdiff : (#(𝒢 \ avoidAt 𝒢 C) : ℝ) ≤ (1 / 2 : ℝ) * (#𝒢 : ℝ) := by
    have hsum : (#(𝒢 \ avoidAt 𝒢 C) : ℝ) ≤ (#C : ℝ) * r⁻¹ * (#𝒢 : ℝ) := calc
      (#(𝒢 \ avoidAt 𝒢 C) : ℝ) ≤ ∑ x ∈ C, (#(𝒢.starAt {x}) : ℝ) := by
        exact_mod_cast card_sdiff_avoidAt_le_sum 𝒢 C
      _ ≤ ∑ _x ∈ C, (r⁻¹ * (#𝒢 : ℝ)) := Finset.sum_le_sum fun x _ ↦ by simpa using hsp {x}
      _ = (#C : ℝ) * r⁻¹ * (#𝒢 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hCle : (#C : ℝ) ≤ (q : ℝ) := by exact_mod_cast hC
    have hCr : (#C : ℝ) * r⁻¹ ≤ 1 / 2 := calc
      (#C : ℝ) * r⁻¹ ≤ (r / 2) * r⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr_pos.le)
      _ = 1 / 2 := by field_simp
    exact hsum.trans (mul_le_mul_of_nonneg_right hCr (Nat.cast_nonneg _))
  have hadd : (#(𝒢 \ avoidAt 𝒢 C) : ℝ) + (#(avoidAt 𝒢 C) : ℝ) = (#𝒢 : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (avoidAt_subset 𝒢 C)
  have h𝒢_pos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢_ne.card_pos
  have havoid_pos : (0 : ℝ) < (#(avoidAt 𝒢 C) : ℝ) := by linarith
  exact ⟨Finset.card_pos.mp (by exact_mod_cast havoid_pos),
    h𝒢_sp.half_subfamily (avoidAt_subset 𝒢 C) (by linarith)⟩

/-- **Kupavskii–Zakharov `(r₀, t)`-spread approximation**: if `𝒜` is an `(r₀, t)`-spread set family
on a finite ground type `α` (`t ≤ Fintype.card α`), `ℱ ⊆ 𝒜` is a `t`-intersecting subfamily of sets
of size at most `k` (`1 ≤ k`), and `2t ≤ 2q ≤ r < r₀` with `2 ^ 12 * log₂(2k) < r`, then there
exist a `t`-intersecting core family `𝒮` of sets of size at most `q` and a remainder `ℱ' ⊆ ℱ`
such that:
1. `ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮`;
2. for every `B ∈ 𝒮`, there is a subfamily `ℱ_B ⊆ ℱ` whose link `ℱ_B.linkAt B` is nonempty and
   `r`-spread;
3. for some `t`-element set `T`, `#ℱ' ≤ r ^ (q + 1) * r₀ ^ (t - q - 1) * #(𝒜.linkAt T)`. -/
theorem kupavskii_zakharov_spread_approx {α : Type*} [Fintype α] [DecidableEq α]
    {k t q : ℕ} {r₀ r : ℝ} {𝒜 ℱ : Finset (Finset α)}
    (hk : 1 ≤ k) (ht_card : t ≤ Fintype.card α)
    (h𝒜_sp : IsRQSpread r₀ t 𝒜)
    (hℱ_sub : ℱ ⊆ 𝒜) (hℱ_sz : ∀ F ∈ ℱ, #F ≤ k)
    (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t)
    (htq : 2 * (t : ℝ) ≤ 2 * (q : ℝ)) (hqr : 2 * (q : ℝ) ≤ r) (hrr₀ : r < r₀)
    (hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) < r) :
    ∃ 𝒮 ℱ' : Finset (Finset α),
      (𝒮 : Set (Finset α)).IsTIntersecting t ∧
      (∀ B ∈ 𝒮, #B ≤ q) ∧
      ℱ' ⊆ ℱ ∧
      ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮 ∧
      (∀ B ∈ 𝒮, ∃ ℱ_B : Finset (Finset α),
        ℱ_B ⊆ ℱ ∧ (ℱ_B.linkAt B).Nonempty ∧ IsSpread r (ℱ_B.linkAt B)) ∧
      (∃ T : Finset α, #T = t ∧
        (#ℱ' : ℝ) ≤ r ^ (q + 1) * r₀ ^ ((t : ℤ) - (q : ℤ) - 1) * (#(𝒜.linkAt T) : ℝ)) := by
  have htq_nat : t ≤ q := by exact_mod_cast (show (t : ℝ) ≤ (q : ℝ) by linarith)
  have hlog2k_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two
      (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hr_pos : 0 < r := by
    have hpow : (4096 : ℝ) ≤ (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) := by
      linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num]
    linarith
  obtain ⟨𝒮, ℱ', h𝒮_le, hℱ'_sub, hcov, hwit, hexT⟩ :=
    kz_peel_iter ht_card htq_nat h𝒜_sp hℱ_sub hr_pos hrr₀ #ℱ ℱ ∅ rfl
      Finset.Subset.rfl (by simp) (by simp) (by simp)
  refine ⟨𝒮, ℱ', ?_, h𝒮_le, hℱ'_sub, hcov, hwit, hexT⟩
  intro S₁ hS₁ S₂ hS₂
  obtain ⟨ℱ₁, hℱ₁_sub, h𝒢₁_ne, h𝒢₁_sp⟩ := hwit S₁ hS₁
  obtain ⟨ℱ₂, hℱ₂_sub, h𝒢₂_ne, h𝒢₂_sp⟩ := hwit S₂ hS₂
  obtain ⟨h𝒢₁'_ne, h𝒢₁'_sp⟩ := avoidAt_half_isSpread h𝒢₁_ne h𝒢₁_sp (h𝒮_le S₂ hS₂) hqr
  obtain ⟨h𝒢₂'_ne, h𝒢₂'_sp⟩ := avoidAt_half_isSpread h𝒢₂_ne h𝒢₂_sp (h𝒮_le S₁ hS₁) hqr
  have hr_half : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) < r / 2 := by
    have hEq : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) =
        2 * ((2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ))) := by ring
    linarith
  obtain ⟨F₁, hF₁, F₂, hF₂, hF₁₂⟩ := exists_disjoint_of_isSpread_gt_two_pow_eleven hk
    h𝒢₁'_ne h𝒢₂'_ne
    (fun P hP ↦ (Finset.card_le_card Finset.subset_union_left).trans
      (hℱ_sz _ (hℱ₁_sub (Finset.mem_linkAt.mp (mem_avoidAt.mp hP).1).2)))
    (fun P hP ↦ (Finset.card_le_card Finset.subset_union_left).trans
      (hℱ_sz _ (hℱ₂_sub (Finset.mem_linkAt.mp (mem_avoidAt.mp hP).1).2)))
    h𝒢₁'_sp h𝒢₂'_sp hr_half hr_half
  obtain ⟨hF₁_link, hF₁S₂⟩ := mem_avoidAt.mp hF₁
  obtain ⟨hF₂_link, hF₂S₁⟩ := mem_avoidAt.mp hF₂
  obtain ⟨hF₁S₁, hF₁U⟩ := Finset.mem_linkAt.mp hF₁_link
  obtain ⟨hF₂S₂, hF₂U⟩ := Finset.mem_linkAt.mp hF₂_link
  have hinter : (F₁ ∪ S₁) ∩ (F₂ ∪ S₂) = S₁ ∩ S₂ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩⟩
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact (Finset.disjoint_left.mp hF₁₂ h1 h2).elim
    · exact (Finset.disjoint_left.mp hF₁S₂ h1 h2).elim
    · exact (Finset.disjoint_left.mp hF₂S₁ h2 h1).elim
    · exact ⟨h1, h2⟩
  rw [← hinter]
  exact hℱ_int (hℱ₁_sub hF₁U) (hℱ₂_sub hF₂U)

/-! ### 3. Minimum Distance to a `t`-Star -/

/-- Minimum distance `min_{|T| = t} |ℱ \ (uniformLayer 𝒞 k)[T]|` from `ℱ` to a `t`-star of the
`k`-uniform layer of `𝒞` on a finite ground type `α` (returning `0` when `Fintype.card α < t`). -/
def minStarDist {α : Type*} [Fintype α] [DecidableEq α]
    (𝒞 ℱ : Finset (Finset α)) (k t : ℕ) : ℕ :=
  if h : ((Finset.univ : Finset α).powersetCard t).Nonempty then
    ((Finset.univ : Finset α).powersetCard t).inf' h
      (fun T ↦ #(ℱ \ (uniformLayer 𝒞 k).starAt T))
  else 0

/-- Definitional unfolding of `minStarDist`. -/
theorem minStarDist_def {α : Type*} [Fintype α] [DecidableEq α]
    (𝒞 ℱ : Finset (Finset α)) (k t : ℕ) :
    minStarDist 𝒞 ℱ k t =
      if h : ((Finset.univ : Finset α).powersetCard t).Nonempty then
        ((Finset.univ : Finset α).powersetCard t).inf' h
          (fun T ↦ #(ℱ \ (uniformLayer 𝒞 k).starAt T))
      else 0 := rfl

/-- When `powersetCard t` on `α` is nonempty, `minStarDist` equals the `Finset.inf'` over all
`t`-element subsets of `α`. -/
@[simp]
theorem minStarDist_eq_inf' {α : Type*} [Fintype α] [DecidableEq α]
    (𝒞 ℱ : Finset (Finset α)) (k t : ℕ)
    (h : ((Finset.univ : Finset α).powersetCard t).Nonempty) :
    minStarDist 𝒞 ℱ k t =
      ((Finset.univ : Finset α).powersetCard t).inf' h
        (fun T ↦ #(ℱ \ (uniformLayer 𝒞 k).starAt T)) := by
  simp [minStarDist, h]

/-- For every `t`-element subset `T : Finset α`, `minStarDist 𝒞 ℱ k t` is at most
`#(ℱ \ (uniformLayer 𝒞 k).starAt T)`. -/
theorem minStarDist_le_card_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    (𝒞 ℱ : Finset (Finset α)) (k : ℕ) {T : Finset α} {t : ℕ} (hT : #T = t) :
    minStarDist 𝒞 ℱ k t ≤ #(ℱ \ (uniformLayer 𝒞 k).starAt T) := by
  have hmem : T ∈ (Finset.univ : Finset α).powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
  have hne : ((Finset.univ : Finset α).powersetCard t).Nonempty := ⟨T, hmem⟩
  rw [minStarDist_eq_inf' 𝒞 ℱ k t hne]
  exact Finset.inf'_le _ hmem

/-- Whenever `t ≤ Fintype.card α`, `minStarDist 𝒞 ℱ k t` is attained at some `t`-subset `T`. -/
theorem exists_card_sdiff_eq_minStarDist {α : Type*} [Fintype α] [DecidableEq α]
    (𝒞 ℱ : Finset (Finset α)) (k : ℕ) {t : ℕ} (ht : t ≤ Fintype.card α) :
    ∃ T : Finset α, #T = t ∧ #(ℱ \ (uniformLayer 𝒞 k).starAt T) = minStarDist 𝒞 ℱ k t := by
  obtain ⟨T₀, -, hT₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α)) (by simpa using ht)
  have hne : ((Finset.univ : Finset α).powersetCard t).Nonempty :=
    ⟨T₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T₀, hT₀⟩⟩
  obtain ⟨T, hTmem, hTeq⟩ := Finset.exists_mem_eq_inf' hne
    (fun S ↦ #(ℱ \ (uniformLayer 𝒞 k).starAt S))
  rw [minStarDist_eq_inf' 𝒞 ℱ k t hne]
  exact ⟨T, (Finset.mem_powersetCard.mp hTmem).2, hTeq.symm⟩

/-- For any subfamily `ℱ ⊆ uniformLayer 𝒞 k` and any `T : Finset α`, the link set difference
`(ℱ.linkAt T) \ ((uniformLayer 𝒞 k).linkAt T)` is empty. -/
theorem linkAt_sdiff_uniformLayer_eq_empty {α : Type*} [DecidableEq α]
    {𝒞 ℱ : Finset (Finset α)} {k : ℕ} (hℱ : ℱ ⊆ uniformLayer 𝒞 k) (T : Finset α) :
    (ℱ.linkAt T) \ ((uniformLayer 𝒞 k).linkAt T) = ∅ :=
  Finset.sdiff_eq_empty_iff_subset.mpr fun _P hP ↦
    Finset.mem_linkAt.mpr ⟨(Finset.mem_linkAt.mp hP).1, hℱ (Finset.mem_linkAt.mp hP).2⟩

/-! ### 4. Main Intersection and Quantitative Stability Theorems -/

private lemma one_sub_mul_le_pow_one_sub {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * z ≤ (1 - z) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    rw [pow_succ]
    have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz₁
    have hmul := mul_le_mul_of_nonneg_right ih h1z
    have hdz2 : 0 ≤ (d : ℝ) * (z * z) := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hz₀ hz₀)
    have hid : (1 - (d : ℝ) * z) * (1 - z) = 1 - ((d : ℝ) + 1) * z + (d : ℝ) * (z * z) := by ring
    linarith

private lemma two_five_seven_div_five_one_two_mul_four_le :
    (1025 / 2048 : ℝ) ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by
  have hpow : ((1025 / 2048 : ℝ)) ^ (16 : ℕ) ≤ ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(15 / 16 : ℝ))) 16, ← Real.rpow_mul zero_le_two,
      show -(15 / 16 : ℝ) * ((16 : ℕ) : ℝ) = -((15 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 16 ≠ 0)).mp hpow

private lemma stability_of_isTriviallyTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k t : ℕ} {𝒞 ℱ : Finset (Finset α)} {E : ℝ}
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k)
    (htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t) :
    (#ℱ : ℝ) ≤
      max (((uniformLayer 𝒞 k).maxDegreeAt t : ℝ) -
            (minStarDist 𝒞 ℱ k t : ℝ) * (2 : ℝ) ^ E)
          ((0.6 : ℝ) * ((uniformLayer 𝒞 k).maxDegreeAt t : ℝ)) := by
  obtain ⟨T₀, hT₀, hsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
  have hℱ_star : ℱ ⊆ (uniformLayer 𝒞 k).starAt T₀ :=
    fun F hF ↦ Finset.mem_starAt.mpr ⟨hℱ_sub hF, hsub hF⟩
  have hsdiff_emp : ℱ \ (uniformLayer 𝒞 k).starAt T₀ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr hℱ_star
  have hm_zero : minStarDist 𝒞 ℱ k t = 0 := by
    have hle := minStarDist_le_card_sdiff 𝒞 ℱ k hT₀
    rw [hsdiff_emp, Finset.card_empty] at hle
    omega
  have hcard_le : #ℱ ≤ (uniformLayer 𝒞 k).maxDegreeAt t :=
    (Finset.card_le_card hℱ_star).trans (Finset.card_starAt_le_maxDegreeAt _ hT₀)
  rw [hm_zero, Nat.cast_zero, zero_mul, sub_zero]
  exact (Nat.cast_le.mpr hcard_le).trans (le_max_left _ _)

private lemma rpow_decay_main {t q : ℕ} {x L B r : ℝ}
    (hx_pos : 0 < x) (hL_eq : L = Real.logb 2 x)
    (hr_eq : r = (1025 / 2048 : ℝ) * x)
    (h4B_lt : 4 * B < ((q + 1 : ℕ) : ℝ))
    (htL_le : (t : ℝ) * L ≤ 2 * B) :
    r ^ (q + 1) * x ^ ((t : ℤ) - (q : ℤ) - 1) ≤ (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) := by
  have hzpow : r ^ (q + 1) * x ^ ((t : ℤ) - (q : ℤ) - 1) =
      (1025 / 2048 : ℝ) ^ (q + 1) * x ^ t := by
    have hexp : (t : ℤ) - (q : ℤ) - 1 = (t : ℤ) + (-(((q + 1 : ℕ) : ℤ))) := by omega
    rw [hexp, zpow_add₀ hx_pos.ne', zpow_natCast, zpow_neg, zpow_natCast, hr_eq, mul_pow]
    field_simp [hx_pos.ne']
  have h1 : (1025 / 2048 : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ (-(15 / 4 : ℝ) * B) := by
    calc (1025 / 2048 : ℝ) ^ (q + 1)
        ≤ ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ (q + 1) :=
          pow_le_pow_left₀ (by norm_num) two_five_seven_div_five_one_two_mul_four_le (q + 1)
      _ = (2 : ℝ) ^ (-(15 / 16 : ℝ) * ((q + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ (-(15 / 4 : ℝ) * B) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2 : x ^ t ≤ (2 : ℝ) ^ (2 * B) := by
    have hx2 : x = (2 : ℝ) ^ L := by
      rw [hL_eq, Real.rpow_logb zero_lt_two (by norm_num) hx_pos]
    calc x ^ t = ((2 : ℝ) ^ L) ^ t := by rw [← hx2]
      _ = (2 : ℝ) ^ ((t : ℝ) * L) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      _ ≤ (2 : ℝ) ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le one_le_two htL_le
  rw [hzpow]
  calc (1025 / 2048 : ℝ) ^ (q + 1) * x ^ t
      ≤ (2 : ℝ) ^ (-(15 / 4 : ℝ) * B) * (2 : ℝ) ^ (2 * B) :=
        mul_le_mul h1 h2 (pow_nonneg hx_pos.le t) (by positivity)
    _ = (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring

private lemma stability_step1_restrictAt {α : Type*} [Fintype α] [DecidableEq α]
    {n k t q : ℕ} {𝒞 ℱ : Finset (Finset α)} {T U : Finset α}
    {x L B r : ℝ}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (hkn : k ≤ n) (htk : t < k)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k)
    (hT : #T = t) (hUk : #U ≤ k) (htq : t ≤ q)
    (hx_eq : x = (n : ℝ) / (k : ℝ)) (hx_ge_8192 : (8192 : ℝ) ≤ x)
    (hL_ge13 : (13 : ℝ) ≤ L)
    (hq1_le_xL : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-18 : ℤ) * (x / L) + 1)
    (hr_eq : r = (1025 / 2048 : ℝ) * x)
    (hdecay : r ^ (q + 1) * x ^ ((t : ℤ) - (q : ℤ) - 1) ≤ (2 : ℝ) ^ (-(7 / 4 : ℝ) * B))
    (hM_lt_2T : ((uniformLayer 𝒞 k).maxDegreeAt t : ℝ) <
      2 * (#((uniformLayer 𝒞 k).linkAt T) : ℝ))
    (hℱ''_le_decay : (#(ℱ \ (uniformLayer 𝒞 k).starAt T) : ℝ) ≤
      (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * ((uniformLayer 𝒞 k).maxDegreeAt t : ℝ))
    (hUheavy : r⁻¹ ^ #U * (#(ℱ \ (uniformLayer 𝒞 k).starAt T) : ℝ) ≤
      (#((ℱ \ (uniformLayer 𝒞 k).starAt T).starAt U) : ℝ)) :
    (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) * (#(ℱ \ (uniformLayer 𝒞 k).starAt T) : ℝ) ≤
      (#(restrictAt (uniformLayer 𝒞 k) T (T ∪ U)) : ℝ) := by
  set 𝒜 := uniformLayer 𝒞 k
  set ℱ'' := ℱ \ 𝒜.starAt T
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_pos : 0 < x := by linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hn_4k : 4 * (k : ℝ) ≤ (n : ℝ) := by
    have := (le_div_iff₀ hk_pos).mp (hx_eq ▸ hx_ge_8192)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_4k_nat : 4 * k ≤ n := by exact_mod_cast hn_4k
  have hks : k + #U ≤ n := by omega
  have hst : #U + t < n := by omega
  have hlem4 := card_restrictAt_uniformLayer_ge h𝒞 hT rfl hks hst
  set pU : ℝ := 1 - ((k : ℝ) - (t : ℝ)) / ((n : ℝ) - (#U : ℝ) - (t : ℝ))
  have hUk_r : (#U : ℝ) ≤ (k : ℝ) := by exact_mod_cast hUk
  have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk.le
  have hden_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (#U : ℝ) - (t : ℝ) := by linarith
  have hfrac_le : ((k : ℝ) - (t : ℝ)) / ((n : ℝ) - (#U : ℝ) - (t : ℝ)) ≤ 2 / x := by
    calc ((k : ℝ) - (t : ℝ)) / ((n : ℝ) - (#U : ℝ) - (t : ℝ))
        ≤ (k : ℝ) / ((n : ℝ) / 2) :=
          div_le_div₀ hk_pos.le (by linarith) (half_pos hn_pos) hden_ge
      _ = 2 / x := by rw [hx_eq]; field_simp
  have hpU_ge_sub : 1 - 2 / x ≤ pU := by dsimp only [pU]; linarith
  have h2x : 2 / x ≤ 1 / 4 := by rw [div_le_iff₀ hx_pos]; linarith
  have hpU_ge_three_fourths : (3 / 4 : ℝ) ≤ pU := by linarith
  have hpU_le1 : pU ≤ 1 := by
    dsimp only [pU]
    exact sub_le_self 1 (div_nonneg (by linarith) (by linarith))
  have hpU_q1 : (1 / 2 : ℝ) ≤ pU ^ (q + 1) := by
    calc (1 / 2 : ℝ)
        ≤ 1 - ((q + 1 : ℕ) : ℝ) * (2 / x) := by
          have hxL : x / L ≤ x := div_le_self hx_pos.le (by linarith)
          have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-18 : ℤ) * x + 1 :=
            hq1_le_xL.trans (add_le_add_left
              (mul_le_mul_of_nonneg_left hxL (by positivity)) 1)
          have hmul : ((q + 1 : ℕ) : ℝ) * (2 / x) ≤
              ((2 : ℝ) ^ (-18 : ℤ) * x + 1) * (2 / x) :=
            mul_le_mul_of_nonneg_right hq1_le (by positivity)
          have hsimp : ((2 : ℝ) ^ (-18 : ℤ) * x + 1) * (2 / x) =
              (2 : ℝ) ^ (-17 : ℤ) + 2 / x := by
            field_simp [hx_pos.ne']
          linarith [show (2 : ℝ) ^ (-17 : ℤ) = (1 / 131072 : ℝ) by norm_num]
      _ ≤ (1 - 2 / x) ^ (q + 1) :=
          one_sub_mul_le_pow_one_sub (by positivity)
            (by rw [div_le_one hx_pos]; linarith) (q + 1)
      _ ≤ pU ^ (q + 1) :=
          pow_le_pow_left₀ (by linarith) hpU_ge_sub (q + 1)
  rw [Finset.union_comm T U]
  by_cases hUq : #U ≤ q
  · have hpU_U : (1 / 2 : ℝ) ≤ pU ^ #U :=
      hpU_q1.trans (pow_le_pow_of_le_one (by positivity) hpU_le1 (by omega))
    have hℱ''_bound : (#ℱ'' : ℝ) ≤
        (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * (2 * (#(𝒜.linkAt T) : ℝ)) :=
      hℱ''_le_decay.trans (mul_le_mul_of_nonneg_left hM_lt_2T.le (by positivity))
    calc (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) * (#ℱ'' : ℝ)
        ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) *
            ((2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * (2 * (#(𝒜.linkAt T) : ℝ))) :=
          mul_le_mul_of_nonneg_left hℱ''_bound (by positivity)
      _ = (((2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) * (2 : ℝ) ^ (-(7 / 4 : ℝ) * B)) * 2) *
            (#(𝒜.linkAt T) : ℝ) := by ring
      _ = (1 / 2 : ℝ) * (#(𝒜.linkAt T) : ℝ) := by
          congr 1
          rw [← Real.rpow_add zero_lt_two,
            show (7 / 4 : ℝ) * B - 2 + -(7 / 4 : ℝ) * B = -((2 : ℕ) : ℝ) by ring,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]
          norm_num
      _ ≤ pU ^ #U * (#(𝒜.linkAt T) : ℝ) :=
          mul_le_mul_of_nonneg_right hpU_U (Nat.cast_nonneg _)
      _ ≤ (#(restrictAt 𝒜 T (U ∪ T)) : ℝ) := hlem4
  · have hq1U : q + 1 ≤ #U := by omega
    set d : ℕ := #U - (q + 1)
    have hU_eq : #U = (q + 1) + d := by omega
    obtain ⟨T_U, hT_U_sub, hT_U_card⟩ := Finset.exists_subset_card_eq (show t ≤ #U by omega)
    have h𝒜_rq : IsRQSpread x t 𝒜 :=
      hx_eq ▸ (isRQSpread_uniformLayer h𝒞 hk hkn).mono_q htk.le
    have hℱ''_U : (#ℱ'' : ℝ) ≤
        (r ^ #U * x⁻¹ ^ (#U - t)) * (2 * (#(𝒜.linkAt T) : ℝ)) := by
      have hs1 : (#ℱ'' : ℝ) ≤ r ^ #U * (#(ℱ''.starAt U) : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_left hUheavy (pow_nonneg hr_pos.le #U)
        rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at hm1
      have hs2 : (#(ℱ''.starAt U) : ℝ) ≤ (#(𝒜.linkAt U) : ℝ) := by
        rw [Finset.card_linkAt]
        exact_mod_cast Finset.card_le_card
          (Finset.starAt_mono (Finset.sdiff_subset.trans hℱ_sub) U)
      have hs3 : (#(𝒜.linkAt U) : ℝ) ≤
          x⁻¹ ^ (#U - t) * (2 * (#(𝒜.linkAt T) : ℝ)) := by
        have hlink := h𝒜_rq.card_linkAt_le hT_U_sub hT_U_card.le
        rw [hT_U_card] at hlink
        have hTU_M : (#(𝒜.linkAt T_U) : ℝ) ≤ 2 * (#(𝒜.linkAt T) : ℝ) := by
          rw [Finset.card_linkAt]
          exact (Nat.cast_le.mpr
            (Finset.card_starAt_le_maxDegreeAt 𝒜 hT_U_card)).trans hM_lt_2T.le
        exact hlink.trans (mul_le_mul_of_nonneg_left hTU_M (by positivity))
      calc (#ℱ'' : ℝ) ≤ r ^ #U * (#(ℱ''.starAt U) : ℝ) := hs1
        _ ≤ r ^ #U * (#(𝒜.linkAt U) : ℝ) :=
            mul_le_mul_of_nonneg_left hs2 (pow_nonneg hr_pos.le #U)
        _ ≤ r ^ #U * (x⁻¹ ^ (#U - t) * (2 * (#(𝒜.linkAt T) : ℝ))) :=
            mul_le_mul_of_nonneg_left hs3 (pow_nonneg hr_pos.le #U)
        _ = (r ^ #U * x⁻¹ ^ (#U - t)) * (2 * (#(𝒜.linkAt T) : ℝ)) := by ring
    have hsplit_pow : r ^ #U * x⁻¹ ^ (#U - t) ≤
        (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * pU ^ d := by
      have hUt_eq : #U - t = (q + 1 - t) + d := by omega
      have hzpow_eq : r ^ (q + 1) * x⁻¹ ^ (q + 1 - t) =
          r ^ (q + 1) * x ^ ((t : ℤ) - (q : ℤ) - 1) := by
        congr 1
        have hexp : (t : ℤ) - (q : ℤ) - 1 = -(((q + 1 - t : ℕ) : ℤ)) := by omega
        rw [hexp, zpow_neg, zpow_natCast, inv_pow]
      have hrx_eq : r * x⁻¹ = 1025 / 2048 := by
        rw [hr_eq]; field_simp [hx_pos.ne']
      have hrx_le_pU : r * x⁻¹ ≤ pU := by linarith
      calc r ^ #U * x⁻¹ ^ (#U - t)
          = (r ^ (q + 1) * x⁻¹ ^ (q + 1 - t)) * (r * x⁻¹) ^ d := by
            rw [hUt_eq, hU_eq, pow_add, pow_add, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * pU ^ d := by
            rw [hzpow_eq]
            exact mul_le_mul hdecay
              (pow_le_pow_left₀ (by rw [hrx_eq]; norm_num) hrx_le_pU d)
              (by rw [hrx_eq]; positivity) (by positivity)
    calc (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) * (#ℱ'' : ℝ)
        ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) *
            (((2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * pU ^ d) *
              (2 * (#(𝒜.linkAt T) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hℱ''_U.trans (mul_le_mul_of_nonneg_right hsplit_pow (by positivity)))
            (by positivity)
      _ = (((2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) * (2 : ℝ) ^ (-(7 / 4 : ℝ) * B)) * 2) *
            pU ^ d * (#(𝒜.linkAt T) : ℝ) := by ring
      _ = (1 / 2 : ℝ) * pU ^ d * (#(𝒜.linkAt T) : ℝ) := by
          congr 2
          rw [← Real.rpow_add zero_lt_two,
            show (7 / 4 : ℝ) * B - 2 + -(7 / 4 : ℝ) * B = -((2 : ℕ) : ℝ) by ring,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]
          norm_num
      _ ≤ (pU ^ (q + 1) * pU ^ d) * (#(𝒜.linkAt T) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpU_q1 (by positivity))
            (Nat.cast_nonneg _)
      _ = pU ^ #U * (#(𝒜.linkAt T) : ℝ) := by rw [← pow_add pU (q + 1) d, ← hU_eq]
      _ ≤ (#(restrictAt 𝒜 T (U ∪ T)) : ℝ) := hlem4

private lemma stability_step2_cross {α : Type*} [DecidableEq α]
    {n k t : ℕ} {𝒞 ℱ : Finset (Finset α)} {T U : Finset α} {x r : ℝ}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (htk : t < k)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k) (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hT : #T = t) (hUk : #U ≤ k) (hUT_lt : #(U ∩ T) < t)
    (hx_eq : x = (n : ℝ) / (k : ℝ)) (hx_ge_8192 : (8192 : ℝ) ≤ x)
    (htx : 2048 * (t : ℝ) ≤ x)
    (hlog13 : (2 : ℝ) ^ 13 * Real.logb 2 (2 * (k : ℝ)) ≤ x)
    (hr_eq : r = (1025 / 2048 : ℝ) * x)
    (h𝒜_rest_pos : (0 : ℝ) < (#(restrictAt (uniformLayer 𝒞 k) T (T ∪ U)) : ℝ))
    (hUlink_ne : ((ℱ \ (uniformLayer 𝒞 k).starAt T).linkAt U).Nonempty)
    (hUlink_sp : IsSpread r ((ℱ \ (uniformLayer 𝒞 k).starAt T).linkAt U)) :
    (#(restrictAt ℱ T (T ∪ U)) : ℝ) <
      (1 / 2 : ℝ) * (#(restrictAt (uniformLayer 𝒞 k) T (T ∪ U)) : ℝ) := by
  by_contra hge
  push Not at hge
  set 𝒜 := uniformLayer 𝒞 k
  set ℱ'' := ℱ \ 𝒜.starAt T
  set 𝒢₁ := restrictAt ℱ'' U (T ∪ U)
  set 𝒢₂ := restrictAt ℱ T (T ∪ U)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_8k : 8 * (k : ℝ) ≤ (n : ℝ) := by
    have := (le_div_iff₀ hk_pos).mp (hx_eq ▸ hx_ge_8192)
    linarith
  have hn_4k_nat : 4 * k ≤ n := by exact_mod_cast (show 4 * (k : ℝ) ≤ (n : ℝ) by linarith)
  have htr_lt : (t : ℝ) < r := by
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    rw [hr_eq]; linarith
  have hTU_sdiff_le : #((T ∪ U) \ U) ≤ t := by
    have hsub : (T ∪ U) \ U ⊆ T := fun z hz ↦ by
      obtain ⟨hzTU, hzU⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp hzTU).resolve_right hzU
    exact hT ▸ Finset.card_le_card hsub
  have h𝒢₁_rsp : 𝒢₁.IsRSpread (r - (t : ℝ)) :=
    isRSpread_restrictAt Finset.subset_union_right
      (hUlink_sp.to_isRSpread hUlink_ne) hTU_sdiff_le htr_lt
  have h𝒢₁_ne : 𝒢₁.Nonempty := (Finset.isRSpread_iff.mp h𝒢₁_rsp).2.1
  have h𝒢₁_sp : IsSpread (r - (t : ℝ)) 𝒢₁ := IsSpread.of_isRSpread h𝒢₁_rsp
  have h𝒢₂_pos : (0 : ℝ) < (#𝒢₂ : ℝ) := by linarith
  have h𝒢₂_ne : 𝒢₂.Nonempty := Finset.card_pos.mp (by exact_mod_cast h𝒢₂_pos)
  have hTU_card_le : #(T ∪ U) ≤ k + t := by
    calc #(T ∪ U) ≤ #T + #U := Finset.card_union_le T U
      _ ≤ t + k := Nat.add_le_add hT.le hUk
      _ = k + t := Nat.add_comm t k
  have h𝒞_rest : IsHereditaryRankGe (n - (k + t)) (restrictAt 𝒞 T (T ∪ U)) :=
    (h𝒞.restrictAt Finset.subset_union_left).mono_rank (by omega)
  have h𝒜_rest_eq : restrictAt 𝒜 T (T ∪ U) =
      uniformLayer (restrictAt 𝒞 T (T ∪ U)) (k - t) := by
    dsimp only [𝒜]
    rw [restrictAt_uniformLayer 𝒞 Finset.subset_union_left (hT ▸ htk.le), hT]
  have h𝒜_rest_sp : IsSpread
      (((n - (k + t) : ℕ) : ℝ) / ((k - t : ℕ) : ℝ))
      (restrictAt 𝒜 T (T ∪ U)) := by
    rw [h𝒜_rest_eq]
    exact (isRQSpread_uniformLayer h𝒞_rest (by omega) (by omega)).isSpread
  have h𝒢₂_sp : IsSpread
      ((((n - (k + t) : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) / 2) 𝒢₂ :=
    h𝒜_rest_sp.half_subfamily (restrictAt_mono_left hℱ_sub T (T ∪ U)) (by linarith)
  have hlog11_le : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) ≤ (1 / 4 : ℝ) * x := by
    linarith [show (2 : ℝ) ^ 13 = 4 * (2 : ℝ) ^ 11 by norm_num]
  have hr₁_gt : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) < r - (t : ℝ) := by
    rw [hr_eq]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hr₂_gt : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) <
      (((n - (k + t) : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) / 2 := by
    have hnum_eq : ((n - (k + t) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub (by omega : k + t ≤ n), Nat.cast_add]; ring
    have hden_pos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k - t by omega)
    have hden_le : ((k - t : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k t
    have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk.le
    have hfrac_ge : (3 / 4 : ℝ) * x ≤
        ((n - (k + t) : ℕ) : ℝ) / ((k - t : ℕ) : ℝ) := by
      rw [hnum_eq, hx_eq]
      calc (3 / 4 : ℝ) * ((n : ℝ) / (k : ℝ)) = ((3 / 4 : ℝ) * (n : ℝ)) / (k : ℝ) := by ring
        _ ≤ ((n : ℝ) - (k : ℝ) - (t : ℝ)) / ((k - t : ℕ) : ℝ) :=
            div_le_div₀ (by linarith) (by linarith) hden_pos hden_le
    linarith
  obtain ⟨P₁, hP₁, P₂, hP₂, hdisj⟩ :=
    exists_disjoint_of_isSpread_gt_two_pow_eleven hk h𝒢₁_ne h𝒢₂_ne
      (fun P hP ↦ (Finset.card_le_card Finset.subset_union_left).trans
        (mem_uniformLayer.mp (hℱ_sub (Finset.mem_sdiff.mp
          (mem_restrictAt Finset.subset_union_right |>.mp hP).2).1)).2.le)
      (fun P hP ↦ (sized_restrictAt_uniformLayer 𝒞 Finset.subset_union_left
        (hT ▸ htk.le) (restrictAt_mono_left hℱ_sub T (T ∪ U) hP)).trans_le
        (Nat.sub_le k #T))
      h𝒢₁_sp h𝒢₂_sp hr₁_gt hr₂_gt
  exact crossIntersecting_restrictAt hℱ_int Finset.sdiff_subset
    Finset.Subset.rfl hUT_lt hP₁ hP₂ hdisj

/-- **Quantitative intersection stability for uniform layers of hereditary families**: let
`0 < n, k, t` satisfy `2 ^ 13 * k * log₂(2k) ≤ n` and `2 ^ 19 * t * k * (log₂(n / k)) ^ 2 ≤ n`, let
`𝒞` be a nonempty hereditary family of rank at least `n` on a finite ground type `α`, and let
`ℱ ⊆ uniformLayer 𝒞 k` be a `t`-intersecting subfamily. With `M = (uniformLayer 𝒞 k).maxDegreeAt t`
and `m = minStarDist 𝒞 ℱ k t`, we have
`|ℱ| ≤ max (M - m * 2 ^ (2 ^ (-20) * (n / (k * log₂(n / k)))), 0.6 * M)`. -/
theorem kupavskii_hereditary_stability {α : Type*} [Fintype α] [DecidableEq α]
    {n k t : ℕ} {𝒞 ℱ : Finset (Finset α)}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (hn₁ : (2 : ℝ) ^ 13 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (n : ℝ))
    (hn₂ : (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 ≤ (n : ℝ))
    (h𝒞 : IsHereditaryRankGe n 𝒞) (h𝒞_ne : 𝒞.Nonempty)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k)
    (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t) :
    (#ℱ : ℝ) ≤
      max (((uniformLayer 𝒞 k).maxDegreeAt t : ℝ) -
            (minStarDist 𝒞 ℱ k t : ℝ) *
              (2 : ℝ) ^ ((2 : ℝ) ^ (-20 : ℤ) *
                ((n : ℝ) / ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))))))
          ((0.6 : ℝ) * ((uniformLayer 𝒞 k).maxDegreeAt t : ℝ)) := by
  set 𝒜 := uniformLayer 𝒞 k
  set M := 𝒜.maxDegreeAt t
  set x : ℝ := (n : ℝ) / (k : ℝ)
  set L : ℝ := Real.logb 2 x
  set E : ℝ := (2 : ℝ) ^ (-20 : ℤ) * ((n : ℝ) / ((k : ℝ) * L))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx_pos : 0 < x := div_pos hn_pos hk_pos
  have hlog2k_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by linarith)
  have hlog13 : (2 : ℝ) ^ 13 * Real.logb 2 (2 * (k : ℝ)) ≤ x := by
    rw [show x = (n : ℝ) / (k : ℝ) from rfl, le_div_iff₀ hk_pos]
    linarith
  have hx_ge_8192 : (8192 : ℝ) ≤ x := by
    linarith [show (2 : ℝ) ^ 13 = 8192 by norm_num]
  have hkn : k ≤ n := by
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by
      have := (le_div_iff₀ hk_pos).mp hx_ge_8192
      linarith
    exact_mod_cast hkn_r
  have hL_ge13 : (13 : ℝ) ≤ L := by
    have h13 : Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) = 13 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [← h13]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [show ((2 : ℝ) ^ (13 : ℕ)) = 8192 by norm_num])
  have hL_pos : 0 < L := by linarith
  have hx_ge_tL2 : (2 : ℝ) ^ 19 * (t : ℝ) * L ^ 2 ≤ x := by
    rw [show x = (n : ℝ) / (k : ℝ) from rfl, le_div_iff₀ hk_pos]
    linarith
  have htx_2048 : 2048 * (t : ℝ) ≤ x := by
    have hL2 : (169 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith [show (2 : ℝ) ^ 19 = 524288 by norm_num]
  have htn : t < n := by
    have htn_r : (t : ℝ) < (n : ℝ) := by
      have hx_gt : (t : ℝ) < x := by linarith
      have hmul := mul_lt_mul_of_pos_right hx_gt hk_pos
      rw [div_mul_cancel₀ (n : ℝ) hk_pos.ne'] at hmul
      nlinarith
    exact_mod_cast htn_r
  have ht_card : t ≤ Fintype.card α := htn.le.trans (h𝒞.le_card_univ_of_nonempty h𝒞_ne)
  by_cases htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t
  · exact stability_of_isTriviallyTIntersecting hℱ_sub htriv
  · by_cases htk : t < k
    · set B : ℝ := (2 : ℝ) ^ (-20 : ℤ) * (x / L)
      have hBE : B = E := by dsimp only [B, E, x]; rw [div_mul_eq_div_div]
      have hB_ge : (13 / 2 : ℝ) ≤ B := by
        have h1 : (2 : ℝ) ^ 19 * L ≤ x / L := by rw [le_div_iff₀ hL_pos]; nlinarith
        dsimp only [B]
        linarith [show (2 : ℝ) ^ (-20 : ℤ) * ((2 : ℝ) ^ 19 * (13 : ℝ)) = 13 / 2 by norm_num]
      set q_real : ℝ := 4 * B
      have hq_real_eq : q_real = (2 : ℝ) ^ (-18 : ℤ) * (x / L) := by
        dsimp only [q_real, B]; norm_num; ring
      set q : ℕ := Nat.floor q_real
      have htL_le : (t : ℝ) * L ≤ 2 * B := by
        have h1 : (2 : ℝ) ^ 19 * ((t : ℝ) * L) ≤ x / L := by
          rw [le_div_iff₀ hL_pos]; nlinarith
        dsimp only [B]
        linarith [show (2 : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = ((2 : ℝ) ^ 19)⁻¹ by norm_num]
      have ht_le_qreal : (t : ℝ) ≤ q_real := by
        have h1 : (t : ℝ) ≤ (t : ℝ) * L := le_mul_of_one_le_right ht_pos.le (by linarith)
        dsimp only [q_real]; linarith
      have htq : t ≤ q := Nat.le_floor ht_le_qreal
      have hq_le_real : (q : ℝ) ≤ q_real := Nat.floor_le (by linarith)
      have hqreal_lt_succ : q_real < ((q + 1 : ℕ) : ℝ) := by
        simpa using Nat.lt_floor_add_one q_real
      set r : ℝ := (1025 / 2048 : ℝ) * x
      have hqr : 2 * (q : ℝ) ≤ r := by
        have hxL : x / L ≤ x := div_le_self hx_pos.le (by linarith)
        have h2q : 2 * q_real ≤ (2 : ℝ) ^ (-17 : ℤ) * x := by
          rw [hq_real_eq]
          linarith [show 2 * (2 : ℝ) ^ (-18 : ℤ) = (2 : ℝ) ^ (-17 : ℤ) by norm_num]
        dsimp only [r]
        linarith [show (2 : ℝ) ^ (-17 : ℤ) = (1 / 131072 : ℝ) by norm_num]
      have hrr₀ : r < x := by dsimp only [r]; linarith
      have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) < r := by
        dsimp only [r]
        linarith [show (2 : ℝ) ^ 13 = 2 * (2 : ℝ) ^ 12 by norm_num]
      have h𝒜_rq : IsRQSpread x t 𝒜 :=
        (isRQSpread_uniformLayer h𝒞 hk hkn).mono_q htk.le
      obtain ⟨𝒮, ℱ', h𝒮_int, h𝒮_le, -, hcov, -, ⟨T₀, hT₀, hℱ'_bound⟩⟩ :=
        kupavskii_zakharov_spread_approx hk ht_card h𝒜_rq hℱ_sub
          (fun F hF ↦ (mem_uniformLayer.mp (hℱ_sub hF)).2.le) hℱ_int
          (by exact_mod_cast Nat.mul_le_mul_left 2 htq) hqr hrr₀ hr_log
      have hdecay : r ^ (q + 1) * x ^ ((t : ℤ) - (q : ℤ) - 1) ≤
          (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) :=
        rpow_decay_main hx_pos rfl rfl hqreal_lt_succ htL_le
      have hdecay_small : (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) ≤ 1 / 512 := by
        calc (2 : ℝ) ^ (-(7 / 4 : ℝ) * B)
            ≤ (2 : ℝ) ^ (-(9 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 1 / 512 := by
              rw [show (-(9 : ℝ)) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
                Real.rpow_natCast]; norm_num
      have hT₀_le_M : (#(𝒜.linkAt T₀) : ℝ) ≤ (M : ℝ) := by
        rw [Finset.card_linkAt]
        exact_mod_cast Finset.card_starAt_le_maxDegreeAt 𝒜 hT₀
      have hℱ'_decay_M : (#ℱ' : ℝ) ≤ (2 : ℝ) ^ (-(7 / 4 : ℝ) * B) * (M : ℝ) :=
        hℱ'_bound.trans (mul_le_mul hdecay hT₀_le_M (Nat.cast_nonneg _) (by positivity))
      have hℱ'_le_M : (#ℱ' : ℝ) ≤ (1 / 512 : ℝ) * (M : ℝ) :=
        hℱ'_decay_M.trans (mul_le_mul_of_nonneg_right hdecay_small (Nat.cast_nonneg _))
      have hℱ_union : (#ℱ : ℝ) ≤ (#(𝒜.starUnion 𝒮) : ℝ) + (#ℱ' : ℝ) := by
        have hsub : ℱ ⊆ 𝒜.starUnion 𝒮 ∪ ℱ' := fun A hA ↦ by
          by_cases hA' : A ∈ ℱ'
          · exact Finset.mem_union_right _ hA'
          · exact Finset.mem_union_left _ (hcov (Finset.mem_sdiff.mpr ⟨hA, hA'⟩))
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases h𝒮_triv : (𝒮 : Set (Finset α)).IsTriviallyTIntersecting t
      · obtain ⟨T, hT, hT_all⟩ := Set.isTriviallyTIntersecting_iff.mp h𝒮_triv
        have hstarUnion_sub : 𝒜.starUnion 𝒮 ⊆ 𝒜.starAt T := fun A hA ↦ by
          obtain ⟨hA𝒜, S, hS, hSA⟩ := Finset.mem_starUnion.mp hA
          exact Finset.mem_starAt.mpr ⟨hA𝒜, (hT_all hS).trans hSA⟩
        by_cases hT_half : (#(𝒜.starAt T) : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ)
        · have hsu : (#(𝒜.starUnion 𝒮) : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) :=
            (Nat.cast_le.mpr (Finset.card_le_card hstarUnion_sub)).trans hT_half
          exact (by linarith : (#ℱ : ℝ) ≤ (0.6 : ℝ) * (M : ℝ)).trans (le_max_right _ _)
        · push Not at hT_half
          have hM_lt_2T : (M : ℝ) < 2 * (#(𝒜.linkAt T) : ℝ) := by
            rw [Finset.card_linkAt]; linarith
          set ℱ'' := ℱ \ 𝒜.starAt T
          by_cases hℱ''_emp : ℱ'' = ∅
          · have hℱ_in_T : ℱ ⊆ 𝒜.starAt T := Finset.sdiff_eq_empty_iff_subset.mp hℱ''_emp
            exact stability_of_isTriviallyTIntersecting hℱ_sub
              ⟨T, hT, fun F hF ↦ (Finset.mem_starAt.mp (hℱ_in_T hF)).2⟩
          · have hℱ''_ne : ℱ''.Nonempty := Finset.nonempty_iff_ne_empty.mpr hℱ''_emp
            have hℱ''_sub_ℱ' : ℱ'' ⊆ ℱ' := fun A hA ↦ by
              obtain ⟨hAℱ, hAnotT⟩ := Finset.mem_sdiff.mp hA
              by_contra hAnot'
              exact hAnotT (hstarUnion_sub (hcov (Finset.mem_sdiff.mpr ⟨hAℱ, hAnot'⟩)))
            have hr_pos : 0 < r := by dsimp only [r]; positivity
            obtain ⟨U, hUheavy, hUstar_ne, hUlink_ne, hUlink_sp⟩ :=
              exists_max_heavy_core_spread hr_pos hℱ''_ne
            obtain ⟨A₀, hA₀_star⟩ := hUstar_ne
            obtain ⟨hA₀_ℱ'', hUA₀⟩ := Finset.mem_starAt.mp hA₀_star
            have hUk : #U ≤ k := (Finset.card_le_card hUA₀).trans
              (mem_uniformLayer.mp (hℱ_sub (Finset.mem_sdiff.mp hA₀_ℱ'').1)).2.le
            have hUT_lt : #(U ∩ T) < t := by
              by_contra hge
              push Not at hge
              have hTU : T ⊆ U := by
                have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                  (by rw [hT]; exact hge)
                exact hEq ▸ Finset.inter_subset_left
              exact (Finset.mem_sdiff.mp hA₀_ℱ'').2
                (Finset.mem_starAt.mpr ⟨hℱ_sub (Finset.mem_sdiff.mp hA₀_ℱ'').1, hTU.trans hUA₀⟩)
            have hstep1 := stability_step1_restrictAt h𝒞 hk hkn htk hℱ_sub hT hUk htq
              rfl hx_ge_8192 hL_ge13
              (by rw [← hq_real_eq]; push_cast; linarith)
              rfl hdecay hM_lt_2T
              ((Nat.cast_le.mpr (Finset.card_le_card hℱ''_sub_ℱ')).trans hℱ'_decay_M)
              hUheavy
            have hℱ''_pos : (0 : ℝ) < (#ℱ'' : ℝ) := by exact_mod_cast hℱ''_ne.card_pos
            have h𝒜_rest_pos : (0 : ℝ) < (#(restrictAt 𝒜 T (T ∪ U)) : ℝ) :=
              lt_of_lt_of_le (mul_pos (by positivity) hℱ''_pos) hstep1
            have hstep2 := stability_step2_cross h𝒞 hk htk hℱ_sub hℱ_int hT hUk hUT_lt
              rfl hx_ge_8192 htx_2048 hlog13 rfl h𝒜_rest_pos hUlink_ne hUlink_sp
            have hsdiff_rest_le : #(restrictAt 𝒜 T (T ∪ U) \ restrictAt ℱ T (T ∪ U)) ≤
                #(𝒜.starAt T \ ℱ) := by
              rw [← restrictAt_sdiff 𝒜 ℱ Finset.subset_union_left]
              have hstar_eq : (𝒜 \ ℱ).starAt T = 𝒜.starAt T \ ℱ := by
                ext A; simp only [Finset.mem_starAt, Finset.mem_sdiff]; tauto
              rw [← hstar_eq]
              exact card_restrictAt_le_card_starAt (𝒜 \ ℱ) T (T ∪ U)
            have hrest_part : (#(restrictAt 𝒜 T (T ∪ U) \ restrictAt ℱ T (T ∪ U)) : ℝ) +
                (#(restrictAt ℱ T (T ∪ U)) : ℝ) = (#(restrictAt 𝒜 T (T ∪ U)) : ℝ) := by
              exact_mod_cast Finset.card_sdiff_add_card_eq_card
                (restrictAt_mono_left hℱ_sub T (T ∪ U))
            have hmiss_ge : ((2 : ℝ) ^ B + 1) * (#ℱ'' : ℝ) ≤ (#(𝒜.starAt T \ ℱ) : ℝ) := by
              have hB_exp : (2 : ℝ) ^ B + 1 ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 3) := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := by
                  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 0 ≤ B)
                have h2 : (2 : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 3) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                have h3 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by
                  rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
                linarith
              have hhalf_step1 : (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 3) * (#ℱ'' : ℝ) ≤
                  (1 / 2 : ℝ) * (#(restrictAt 𝒜 T (T ∪ U)) : ℝ) := by
                have hpow_eq : (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 3) =
                    (1 / 2 : ℝ) * (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 2) := by
                  rw [show (7 / 4 : ℝ) * B - 3 = ((7 / 4 : ℝ) * B - 2) - 1 by ring,
                    Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
                rw [hpow_eq, mul_assoc]
                exact mul_le_mul_of_nonneg_left hstep1 (by norm_num)
              have hsdiff_cast : (#(restrictAt 𝒜 T (T ∪ U) \ restrictAt ℱ T (T ∪ U)) : ℝ) ≤
                  (#(𝒜.starAt T \ ℱ) : ℝ) := by exact_mod_cast hsdiff_rest_le
              calc ((2 : ℝ) ^ B + 1) * (#ℱ'' : ℝ)
                  ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) * B - 3) * (#ℱ'' : ℝ) :=
                    mul_le_mul_of_nonneg_right hB_exp (Nat.cast_nonneg _)
                _ ≤ (1 / 2 : ℝ) * (#(restrictAt 𝒜 T (T ∪ U)) : ℝ) := hhalf_step1
                _ ≤ (#(𝒜.starAt T \ ℱ) : ℝ) := by linarith
            have hpart1 : (#(ℱ ∩ 𝒜.starAt T) : ℝ) + (#ℱ'' : ℝ) = (#ℱ : ℝ) := by
              exact_mod_cast Finset.card_inter_add_card_sdiff ℱ (𝒜.starAt T)
            have hpart2 : (#(𝒜.starAt T \ ℱ) : ℝ) + (#(ℱ ∩ 𝒜.starAt T) : ℝ) =
                (#(𝒜.starAt T) : ℝ) := by
              rw [Finset.inter_comm]
              exact_mod_cast Finset.card_sdiff_add_card_inter (𝒜.starAt T) ℱ
            have hT_le_M : (#(𝒜.starAt T) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast Finset.card_starAt_le_maxDegreeAt 𝒜 hT
            have hm_le : (minStarDist 𝒞 ℱ k t : ℝ) ≤ (#ℱ'' : ℝ) := by
              exact_mod_cast minStarDist_le_card_sdiff 𝒞 ℱ k hT
            have hm_mul : (minStarDist 𝒞 ℱ k t : ℝ) * (2 : ℝ) ^ B ≤
                (#ℱ'' : ℝ) * (2 : ℝ) ^ B :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
            rw [← hBE]
            exact (by linarith : (#ℱ : ℝ) ≤
              (M : ℝ) - (minStarDist 𝒞 ℱ k t : ℝ) * (2 : ℝ) ^ B).trans (le_max_left _ _)
      · have h𝒮_nontriv : 𝒮.IsNontriviallyTIntersecting t :=
          Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr
            ⟨h𝒮_int, h𝒮_triv⟩
        have hεr : (2 : ℝ) ^ 17 * (q : ℝ) * Real.logb 2 (q : ℝ) ≤ (1 / 2 : ℝ) * x := by
          have hq2 : 2 ≤ q := Nat.le_floor (by dsimp only [q_real]; norm_num; linarith)
          have hqx : (q : ℝ) ≤ x := by
            have hxL : x / L ≤ x := div_le_self hx_pos.le (by linarith)
            have hqL : q_real ≤ x := by
              rw [hq_real_eq]
              linarith [show (2 : ℝ) ^ (-18 : ℤ) = (1 / 262144 : ℝ) by norm_num]
            linarith
          have hlog_q : Real.logb 2 (q : ℝ) ≤ L :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hqx
          have hlog_nonneg : 0 ≤ Real.logb 2 (q : ℝ) :=
            Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ q by omega))
          calc (2 : ℝ) ^ 17 * (q : ℝ) * Real.logb 2 (q : ℝ)
              ≤ (2 : ℝ) ^ 17 * q_real * L :=
                mul_le_mul (mul_le_mul_of_nonneg_left hq_le_real (by positivity))
                  hlog_q hlog_nonneg (by positivity)
            _ = (1 / 2 : ℝ) * x := by
                rw [hq_real_eq]
                have hsimp : (x / L) * L = x := div_mul_cancel₀ x hL_pos.ne'
                calc (2 : ℝ) ^ 17 * ((2 : ℝ) ^ (-18 : ℤ) * (x / L)) * L
                    = ((2 : ℝ) ^ 17 * (2 : ℝ) ^ (-18 : ℤ)) * ((x / L) * L) := by ring
                  _ = (1 / 2 : ℝ) * x := by rw [hsimp]; norm_num
        obtain ⟨T₁, hT₁, hsu⟩ := starUnion_le_of_nontrivially_tIntersecting_of_le_card
          (ε := 1 / 2) ⟨by norm_num, by norm_num⟩ ht ht_card hεr
          (isWeaklySpread_uniformLayer h𝒞 hk hkn htk.le) h𝒮_nontriv h𝒮_le
        have hT₁_le_M : (#(𝒜.starAt T₁) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Finset.card_starAt_le_maxDegreeAt 𝒜 hT₁
        have hsu_M : (#(𝒜.starUnion 𝒮) : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) :=
          hsu.trans (mul_le_mul_of_nonneg_left hT₁_le_M (by norm_num))
        exact (by linarith : (#ℱ : ℝ) ≤ (0.6 : ℝ) * (M : ℝ)).trans (le_max_right _ _)
    · exfalso
      apply htriv
      rcases eq_or_lt_of_le (not_lt.mp htk) with rfl | hkt
      · by_cases hemp : ℱ = ∅
        · subst hemp
          obtain ⟨T₀, -, hT₀⟩ := Finset.exists_subset_card_eq
            (s := (Finset.univ : Finset α)) (by simpa using ht_card)
          exact ⟨T₀, hT₀, fun _F hF ↦ (Finset.notMem_empty _ hF).elim⟩
        · obtain ⟨A₀, hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hA₀c : #A₀ = k := (mem_uniformLayer.mp (hℱ_sub hA₀)).2
          refine ⟨A₀, hA₀c, fun B hB ↦ ?_⟩
          have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hA₀c]; exact hℱ_int hA₀ hB)
          exact hEq ▸ Finset.inter_subset_right
      · have hemp : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          have hAc : #A = k := (mem_uniformLayer.mp (hℱ_sub hA)).2
          have hge : t ≤ #A := by simpa using hℱ_int hA hA
          omega
        subst hemp
        obtain ⟨T₀, -, hT₀⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset α)) (by simpa using ht_card)
        exact ⟨T₀, hT₀, fun _F hF ↦ (Finset.notMem_empty _ hF).elim⟩

/-- **Extremal `t`-intersecting star bound for uniform layers of hereditary families**: let
`0 < n, k, t` satisfy `2 ^ 13 * k * log₂(2k) ≤ n` and `2 ^ 19 * t * k * (log₂(n / k)) ^ 2 ≤ n`, let
`𝒞` be a nonempty hereditary family of rank at least `n` on a finite ground type `α`, and let
`ℱ ⊆ uniformLayer 𝒞 k` be `t`-intersecting. Then there exists a `t`-element subset `T` such that
`#ℱ ≤ #((uniformLayer 𝒞 k).linkAt T)` (and equivalently `#ℱ ≤ #((uniformLayer 𝒞 k).starAt T)`). -/
theorem kupavskii_hereditary_intersecting {α : Type*} [Finite α] [DecidableEq α]
    {n k t : ℕ} {𝒞 ℱ : Finset (Finset α)}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (hn₁ : (2 : ℝ) ^ 13 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (n : ℝ))
    (hn₂ : (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 ≤ (n : ℝ))
    (h𝒞 : IsHereditaryRankGe n 𝒞) (h𝒞_ne : 𝒞.Nonempty)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k)
    (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ∃ T : Finset α, #T = t ∧
      #ℱ ≤ #((uniformLayer 𝒞 k).linkAt T) ∧
      #ℱ ≤ #((uniformLayer 𝒞 k).starAt T) := by
  have := Fintype.ofFinite α
  have hstab := kupavskii_hereditary_stability hn hk ht hn₁ hn₂ h𝒞 h𝒞_ne hℱ_sub hℱ_int
  set M := (uniformLayer 𝒞 k).maxDegreeAt t
  have hmax_le : max ((M : ℝ) - (minStarDist 𝒞 ℱ k t : ℝ) *
        (2 : ℝ) ^ ((2 : ℝ) ^ (-20 : ℤ) *
          ((n : ℝ) / ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))))))
      ((0.6 : ℝ) * (M : ℝ)) ≤ (M : ℝ) := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) M])
    exact sub_le_self (M : ℝ) (by positivity)
  have hℱ_le_M : #ℱ ≤ M := by exact_mod_cast hstab.trans hmax_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2k_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two
      (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hx_ge : (8192 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    nlinarith [show (2 : ℝ) ^ 13 = 8192 by norm_num]
  have hL_ge13 : (13 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    have h13 : Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) = 13 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [← h13]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [show ((2 : ℝ) ^ (13 : ℕ)) = 8192 by norm_num])
  have htn : t ≤ n := by
    have htn_r : (t : ℝ) ≤ (n : ℝ) := by
      have hL2 : (1 : ℝ) ≤ (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 := by nlinarith
      have htk_ge : (t : ℝ) ≤ (t : ℝ) * (k : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg t) (by exact_mod_cast hk)
      have hmul1 : (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * 1 ≤
          (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith [show (2 : ℝ) ^ 19 = 524288 by norm_num, Nat.cast_nonneg (α := ℝ) t]
    exact_mod_cast htn_r
  have ht_card : t ≤ Fintype.card α := htn.trans (h𝒞.le_card_univ_of_nonempty h𝒞_ne)
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_card_starAt_eq_maxDegreeAt (uniformLayer 𝒞 k) ht_card
  refine ⟨T, hT, ?_, hTmax.symm ▸ hℱ_le_M⟩
  rw [Finset.card_linkAt, hTmax]
  exact hℱ_le_M

/-- **`Fin N` specialization of the main hereditary `t`-intersection and stability theorem**: for
`0 < n, k, t` satisfying `2 ^ 13 * k * log₂(2k) ≤ n` and `2 ^ 19 * t * k * (log₂(n / k)) ^ 2 ≤ n`,
any nonempty hereditary family `𝒞 ⊆ 2 ^ (Fin N)` of rank at least `n`, and any `t`-intersecting
subfamily `ℱ ⊆ uniformLayer 𝒞 k`, there exists `T ⊆ Fin N` of size `t` with
`#ℱ ≤ #((uniformLayer 𝒞 k).linkAt T)`, and `#ℱ` satisfies the quantitative `minStarDist` stability
bound. -/
theorem kupavskii_hereditary_theorem_fin {N n k t : ℕ}
    {𝒞 ℱ : Finset (Finset (Fin N))}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (hn₁ : (2 : ℝ) ^ 13 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (n : ℝ))
    (hn₂ : (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 ≤ (n : ℝ))
    (h𝒞 : IsHereditaryRankGe n 𝒞) (h𝒞_ne : 𝒞.Nonempty)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k)
    (hℱ_int : (ℱ : Set (Finset (Fin N))).IsTIntersecting t) :
    (∃ T : Finset (Fin N), #T = t ∧ #ℱ ≤ #((uniformLayer 𝒞 k).linkAt T)) ∧
    (#ℱ : ℝ) ≤
      max (((uniformLayer 𝒞 k).maxDegreeAt t : ℝ) -
            (minStarDist 𝒞 ℱ k t : ℝ) *
              (2 : ℝ) ^ ((2 : ℝ) ^ (-20 : ℤ) *
                ((n : ℝ) / ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ))))))
          ((0.6 : ℝ) * ((uniformLayer 𝒞 k).maxDegreeAt t : ℝ)) := by
  obtain ⟨T, hT, hlink, -⟩ :=
    kupavskii_hereditary_intersecting hn hk ht hn₁ hn₂ h𝒞 h𝒞_ne hℱ_sub hℱ_int
  exact ⟨⟨T, hT, hlink⟩, kupavskii_hereditary_stability hn hk ht hn₁ hn₂ h𝒞 h𝒞_ne hℱ_sub hℱ_int⟩

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness**: on `N = 2 ^ 33`, `n = 2 ^ 32`, `k = 3`, `t = 1`,
there exist a nonempty non-boolean hereditary simplicial complex `𝒞` of rank `n` on `Fin N` (formed
by two distinct `n`-element facets, with `𝒞 ≠ Finset.univ`) and a nonempty non-star `1`-intersecting
`3`-uniform subfamily `ℱ ⊆ uniformLayer 𝒞 3` (`1 ≤ minStarDist 𝒞 ℱ 3 1`) simultaneously satisfying
every hypothesis of `kupavskii_hereditary_theorem_fin`. -/
theorem exists_intended_domain_kupavskii_theorem :
    ∃ (N n k t : ℕ) (𝒞 ℱ : Finset (Finset (Fin N))),
      0 < N ∧ 0 < n ∧ 0 < k ∧ 0 < t ∧
      (2 : ℝ) ^ 13 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (n : ℝ) ∧
      (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 ≤ (n : ℝ) ∧
      IsHereditaryRankGe n 𝒞 ∧ 𝒞.Nonempty ∧ 𝒞 ≠ Finset.univ ∧
      ℱ ⊆ uniformLayer 𝒞 k ∧ ℱ.Nonempty ∧
      (ℱ : Set (Finset (Fin N))).IsTIntersecting t ∧
      1 ≤ minStarDist 𝒞 ℱ k t := by
  let N : ℕ := 2 ^ 33
  let n : ℕ := 2 ^ 32
  have hnN : n ≤ N := by norm_num [n, N]
  have hn1N : n + 1 ≤ N := by norm_num [n, N]
  let emb₀ : Fin n ↪ Fin N := Fin.castLEEmb hnN
  let emb₁ : Fin n ↪ Fin N :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
  let S₀ : Finset (Fin N) := (Finset.univ : Finset (Fin n)).map emb₀
  let S₁ : Finset (Fin N) := (Finset.univ : Finset (Fin n)).map emb₁
  let 𝒞 : Finset (Finset (Fin N)) := S₀.powerset ∪ S₁.powerset
  let v₀ : Fin N := ⟨0, by norm_num [N]⟩
  let v₁ : Fin N := ⟨1, by norm_num [N]⟩
  let v₂ : Fin N := ⟨2, by norm_num [N]⟩
  let v₃ : Fin N := ⟨3, by norm_num [N]⟩
  let V : Finset (Fin N) := {v₀, v₁, v₂, v₃}
  let ℱ : Finset (Finset (Fin N)) := V.powersetCard 3
  have hS₀_card : #S₀ = n := by simp [S₀]
  have hS₁_card : #S₁ = n := by simp [S₁]
  have hv_mem_S₀ : ∀ v ∈ V, v ∈ S₀ := by
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
    · simp only [S₀, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨_, by norm_num [n, v₀, v₁, v₂, v₃]⟩, rfl⟩
  have hV_sub_S₀ : V ⊆ S₀ := hv_mem_S₀
  have h01 : v₀ ≠ v₁ := Fin.ne_of_val_ne (by decide)
  have h02 : v₀ ≠ v₂ := Fin.ne_of_val_ne (by decide)
  have h03 : v₀ ≠ v₃ := Fin.ne_of_val_ne (by decide)
  have h12 : v₁ ≠ v₂ := Fin.ne_of_val_ne (by decide)
  have h13 : v₁ ≠ v₃ := Fin.ne_of_val_ne (by decide)
  have h23 : v₂ ≠ v₃ := Fin.ne_of_val_ne (by decide)
  have hV_card : #V = 4 := by simp [V, h01, h02, h03, h12, h13, h23]
  refine ⟨N, n, 3, 1, 𝒞, ℱ, by positivity, by positivity, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast [n]
    have hlog6 : Real.logb 2 (2 * (3 : ℝ)) ≤ 3 := calc
      Real.logb 2 (2 * (3 : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num)
      _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    nlinarith [show (2 : ℝ) ^ 13 = 8192 by norm_num,
      show (2 : ℝ) ^ 32 = 4294967296 by norm_num]
  · push_cast [n]
    have hlog_pos : 0 ≤ Real.logb 2 ((2 : ℝ) ^ 32 / (3 : ℝ)) :=
      Real.logb_nonneg one_lt_two (by norm_num)
    have hlog_le32 : Real.logb 2 ((2 : ℝ) ^ 32 / (3 : ℝ)) ≤ 32 := by
      have h32 : Real.logb 2 ((2 : ℝ) ^ (32 : ℕ)) = 32 := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
      rw [← h32]
      exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
    have hsq : (Real.logb 2 ((2 : ℝ) ^ 32 / (3 : ℝ))) ^ 2 ≤ 1024 := by
      have := pow_le_pow_left₀ hlog_pos hlog_le32 2
      linarith
    linarith [show (2 : ℝ) ^ 19 = 524288 by norm_num,
      show (2 : ℝ) ^ 32 = 4294967296 by norm_num]
  · refine isHereditaryRankGe_iff_forall_exists_superset.mpr ⟨fun A B hBA hA ↦ ?_, fun F hF ↦ ?_⟩
    · rcases Finset.mem_union.mp hA with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr
          (hBA.trans (Finset.mem_powerset.mp h0)))
      · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr
          (hBA.trans (Finset.mem_powerset.mp h1)))
    · rcases Finset.mem_union.mp hF with h0 | h1
      · exact ⟨S₀, Finset.mem_union_left _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
          Finset.mem_powerset.mp h0, hS₀_card.ge⟩
      · exact ⟨S₁, Finset.mem_union_right _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
          Finset.mem_powerset.mp h1, hS₁_card.ge⟩
  · exact ⟨∅, Finset.mem_union_left _ (Finset.empty_mem_powerset S₀)⟩
  · intro hEq
    let en : Fin N := ⟨n, by omega⟩
    have hmem : ({v₀, en} : Finset (Fin N)) ∈ 𝒞 := hEq ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h0 | h1
    · have hen : en ∈ S₀ := (Finset.mem_powerset.mp h0) (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self en))
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hen
      have hlt : (emb₀ i).1 < n := i.2
      rw [hi] at hlt
      exact lt_irrefl n hlt
    · have hv0 : v₀ ∈ S₁ := (Finset.mem_powerset.mp h1) (Finset.mem_insert_self v₀ _)
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hv0
      have hpos : 0 < (emb₁ i).1 := Nat.succ_pos i.1
      rw [hi] at hpos
      exact Nat.not_lt_zero 0 hpos
  · intro F hF
    obtain ⟨hFV, hFc⟩ := Finset.mem_powersetCard.mp hF
    exact mem_uniformLayer.mpr ⟨Finset.mem_union_left _
      (Finset.mem_powerset.mpr (hFV.trans hV_sub_S₀)), hFc⟩
  · refine Finset.card_pos.mp ?_
    rw [Finset.card_powersetCard, hV_card]
    decide
  · intro A hA B hB
    obtain ⟨hAV, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBV, hBc⟩ := Finset.mem_powersetCard.mp hB
    have hunion_le : #(A ∪ B) ≤ 4 := hV_card ▸ Finset.card_le_card (Finset.union_subset hAV hBV)
    have hadd := Finset.card_union_add_card_inter A B
    omega
  · obtain ⟨T, hT, hTeq⟩ := exists_card_sdiff_eq_minStarDist 𝒞 ℱ 3
      (by rw [Fintype.card_fin]; norm_num [N] : 1 ≤ Fintype.card (Fin N))
    rw [← hTeq]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT
    by_cases hxV : x ∈ V
    · refine Finset.card_pos.mpr ⟨V.erase x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x V, by
          rw [Finset.card_erase_of_mem hxV, hV_card]⟩
      · intro hstar
        exact Finset.notMem_erase x V
          (Finset.singleton_subset_iff.mp (Finset.mem_starAt.mp hstar).2)
    · have h012_card : #({v₀, v₁, v₂} : Finset (Fin N)) = 3 := by simp [h01, h02, h12]
      have h012_sub : ({v₀, v₁, v₂} : Finset (Fin N)) ⊆ V := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_self v₀ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _))
      refine Finset.card_pos.mpr ⟨{v₀, v₁, v₂}, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powersetCard.mpr ⟨h012_sub, h012_card⟩
      · intro hstar
        exact hxV (h012_sub (Finset.singleton_subset_iff.mp (Finset.mem_starAt.mp hstar).2))

end Papers.arxiv_2311_02246

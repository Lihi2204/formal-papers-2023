module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06423.Asymptotics
public import Papers.arxiv_2305_06423.SelfDualExistence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Distance and Rate Bounds for Reed–Muller CSS and CSS-T Codes

Formalization of the opening results of Section 4 (`\label{s:CSS-T-RM}`, lines 178–229 of
`main-3.tex`) of Andrade et al., *CSS-T Codes From Reed Muller Codes* (`arXiv:2305.06423v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_06423.euclideanDual_top_eq_bot`,
  `Papers.arxiv_2305_06423.lt_of_rmCode_eq_top`,
  `Papers.arxiv_2305_06423.rmCode_not_le_euclideanDual_of_le`,
  `Papers.arxiv_2305_06423.finrank_rmCode_strictMono`, and
  `Papers.arxiv_2305_06423.le_of_rmCode_le`: structural order, dimension, and duality helpers
  for binary Reed–Muller codes $\mathrm{RM}(r, m)$.
* `Papers.arxiv_2305_06423.cssCodeOfPair_rmCode_distX_le`,
  `Papers.arxiv_2305_06423.cssCodeOfPair_rmCode_distZ_le`,
  `Papers.arxiv_2305_06423.isNonDegenerateCSS_cssCodeOfPair_rmCode`,
  `Papers.arxiv_2305_06423.cssCodeOfPair_rmCode_minDist_eq`,
  `Papers.arxiv_2305_06423.cssRelMinDist_rmCode_le`,
  `Papers.arxiv_2305_06423.tendsto_cssRelMinDist_rmCode_zero`,
  `Papers.arxiv_2305_06423.isNonDegenerate_and_tendsto_cssRelMinDist_rmCode_zero`, and
  `Papers.arxiv_2305_06423.not_nonvanishing_cssRelMinDist_rmCode` (Corollary 7): every CSS
  code built from binary Reed–Muller codes is non-degenerate, has exact distance
  $\min(2^{m - r_1}, 2^{r_2 + 1})$ when $r_2 < r_1 \le m$, and any such sequence with
  $m(s) \to \infty$ has vanishing asymptotic relative minimum distance.
* `Papers.arxiv_2305_06423.rmCode_le_euclideanDual_iff`,
  `Papers.arxiv_2305_06423.cssRate_le_half_of_rmCode`,
  `Papers.arxiv_2305_06423.cssRate_lt_half_of_rmCode`,
  `Papers.arxiv_2305_06423.cssRate_rmCode_le_half`,
  `Papers.arxiv_2305_06423.cssRate_rmCode_lt_half`, and
  `Papers.arxiv_2305_06423.tendsto_cssRate_rmCode_half_optimal` (Lemma 8):
  any CSS-T code $\mathrm{CSS}(C_1, \mathrm{RM}(r_2, m))$ satisfies $C_1 \subseteq C_1^\perp$
  and has rate strictly less than $1 / 2$, while $\mathrm{CSS}(\mathrm{RM}(\lfloor(m-1)/2\rfloor,
  m), \mathrm{RM}(0, m))$ achieves rate $1 / 2$ asymptotically.

## Source correspondence

* Section 4 (`main-3.tex`, lines 178–229): Corollary 7 (lines 190–196) and Lemma 8
  (`\label{l:rate}`, lines 210–219).
-/

public section

namespace Papers.arxiv_2305_06423

open Filter Matrix Module Submodule TauCeti
open scoped Topology

section VanishingQuantumDistance

/-- The Euclidean dual of the full binary code `⊤` on `Fin m → ZMod 2` is `⊥`. -/
theorem euclideanDual_top_eq_bot (m : ℕ) :
    (⊤ : LinearCode (ZMod 2) (Fin m → ZMod 2)).euclideanDual = ⊥ := by
  ext x
  simp only [Submodule.mem_euclideanDual, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  constructor
  · intro h
    ext i
    simpa using h (Pi.single i 1)
  · rintro rfl y
    simp

/-- If `rmCode r m` equals the full ambient space `⊤`, then `m ≤ r`. -/
theorem lt_of_rmCode_eq_top {r m : ℕ} (htop : rmCode r m = ⊤) : m ≤ r := by
  by_contra hlt
  push Not at hlt
  have hfin : Module.finrank (ZMod 2) (rmCode r m) = 2 ^ m := by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  rw [finrank_rmCode] at hfin
  have hlt_sum : ∑ i ∈ Finset.range (r + 1), m.choose i <
      ∑ i ∈ Finset.range (m + 1), m.choose i := by
    refine Finset.sum_lt_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hlt.le))
      (Finset.mem_range.mpr (Nat.lt_succ_self m)) (by simp; omega) ?_
      (fun _ _ _ ↦ Nat.zero_le _)
    exact Nat.choose_pos le_rfl
  rw [Nat.sum_range_choose] at hlt_sum
  omega

/-- For `m ≤ r`, `rmCode r m` is not self-orthogonal. -/
theorem rmCode_not_le_euclideanDual_of_le {r m : ℕ} (hmr : m ≤ r) :
    ¬ rmCode r m ≤ (rmCode r m).euclideanDual := by
  intro hself
  rw [rmCode_eq_top_of_le hmr, euclideanDual_top_eq_bot, top_le_iff] at hself
  have hne : (1 : (Fin m → ZMod 2) → ZMod 2) ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp at this
  have hmem : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ (⊤ : LinearCode (ZMod 2) (Fin m → ZMod 2)) :=
    Submodule.mem_top
  rw [hself.symm, Submodule.mem_bot] at hmem
  exact absurd hmem hne

/-- The dimension `Module.finrank (ZMod 2) (rmCode · m)` is strictly monotone on `[0, m]`. -/
theorem finrank_rmCode_strictMono {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    Module.finrank (ZMod 2) (rmCode a m) < Module.finrank (ZMod 2) (rmCode b m) := by
  rw [finrank_rmCode, finrank_rmCode]
  have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) :=
    Finset.range_mono (Nat.succ_le_succ hab.le)
  have hmem : a + 1 ∈ Finset.range (b + 1) \ Finset.range (a + 1) := by
    simp only [Finset.mem_sdiff, Finset.mem_range]
    omega
  have hpos : 0 < m.choose (a + 1) := Nat.choose_pos (by omega)
  have hsum := Finset.sum_sdiff (f := fun i ↦ m.choose i) hsub
  have hsdiff_pos : 0 < ∑ i ∈ Finset.range (b + 1) \ Finset.range (a + 1), m.choose i :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨a + 1, hmem, hpos⟩
  omega

/-- For `r₂ ≤ m`, containment `rmCode r₂ m ≤ rmCode r₁ m` implies `r₂ ≤ r₁`. -/
theorem le_of_rmCode_le {r₁ r₂ m : ℕ} (hr₂ : r₂ ≤ m)
    (h : rmCode r₂ m ≤ rmCode r₁ m) : r₂ ≤ r₁ := by
  by_contra hlt
  push Not at hlt
  have hdim_lt := finrank_rmCode_strictMono hlt hr₂
  have hdim_le := Submodule.finrank_mono h
  omega

/-- Upper bound on the X-distance of `cssCodeOfPair h` for nested Reed–Muller codes
`rmCode r₂ m < rmCode r₁ m`. -/
theorem cssCodeOfPair_rmCode_distX_le {r₁ r₂ m : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ < r₁)
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    (cssCodeOfPair h).distX ≤ 2 ^ (m - r₁) := by
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (by simpa using hr₁)
  let x : (Fin m → ZMod 2) → ZMod 2 :=
    TauCeti.flatIndicator (ZMod 2) (TauCeti.coordOneFlat S : Set (Fin m → ZMod 2))
  have hx_mem : x ∈ (cssCodeOfPair h).codeX := by
    rw [cssCodeOfPair_codeX, rmCode_def]
    refine TauCeti.flatIndicator_mem_reedMullerCode_of_finrank hr₁
      (TauCeti.coordAffineSubspace_nonempty S 1) ?_
    rw [TauCeti.finrank_direction_coordOneFlat, hScard]
  have hx_norm : hammingNorm x = 2 ^ (m - r₁) := by
    rw [TauCeti.hammingNorm_flatIndicator, TauCeti.coordOneFlat_def,
      TauCeti.ncard_affineSubspace_eq_pow_finrank_direction
        (TauCeti.coordAffineSubspace_nonempty S 1),
      TauCeti.finrank_direction_coordAffineSubspace, hScard]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hx_norm
    exact absurd hx_norm.symm (pow_ne_zero _ (by norm_num))
  have hx_not_stab : x ∉ (cssCodeOfPair h).stabX := by
    rw [cssCodeOfPair_stabX]
    intro hx₂
    have hle := TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega : r₂ ≤ m) hx₂ hx_ne
    rw [hx_norm] at hle
    have hpow : 2 ^ (m - r₁) < 2 ^ (m - r₂) :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega)
    omega
  exact (CSSCode.distX_le (cssCodeOfPair h) hx_mem hx_not_stab).trans_eq hx_norm

/-- Upper bound on the Z-distance of `cssCodeOfPair h` for nested Reed–Muller codes
`rmCode r₂ m < rmCode r₁ m`. -/
theorem cssCodeOfPair_rmCode_distZ_le {r₁ r₂ m : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ < r₁)
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    (cssCodeOfPair h).distZ ≤ 2 ^ (r₂ + 1) := by
  let r₂' : ℕ := m - 1 - r₂
  have hr₂'_le : r₂' ≤ m := by omega
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (by simpa using hr₂'_le)
  let z : (Fin m → ZMod 2) → ZMod 2 :=
    TauCeti.flatIndicator (ZMod 2) (TauCeti.coordOneFlat T : Set (Fin m → ZMod 2))
  have hz_mem : z ∈ (cssCodeOfPair h).codeZ := by
    rw [cssCodeOfPair_codeZ, euclideanDual_rmCode (by omega : r₂ < m), rmCode_def]
    refine TauCeti.flatIndicator_mem_reedMullerCode_of_finrank hr₂'_le
      (TauCeti.coordAffineSubspace_nonempty T 1) ?_
    rw [TauCeti.finrank_direction_coordOneFlat, hTcard]
  have hz_norm : hammingNorm z = 2 ^ (r₂ + 1) := by
    rw [TauCeti.hammingNorm_flatIndicator, TauCeti.coordOneFlat_def,
      TauCeti.ncard_affineSubspace_eq_pow_finrank_direction
        (TauCeti.coordAffineSubspace_nonempty T 1),
      TauCeti.finrank_direction_coordAffineSubspace, hTcard]
    congr 1
    omega
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hz_norm
    exact absurd hz_norm.symm (pow_ne_zero _ (by norm_num))
  have hz_not_stab : z ∉ (cssCodeOfPair h).stabZ := by
    rw [cssCodeOfPair_stabZ]
    intro hz₁
    by_cases hr₁_lt : r₁ < m
    · rw [euclideanDual_rmCode hr₁_lt] at hz₁
      have hle := TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega : m - 1 - r₁ ≤ m)
        hz₁ hz_ne
      rw [hz_norm] at hle
      have hpow : 2 ^ (r₂ + 1) < 2 ^ (m - (m - 1 - r₁)) :=
        Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega)
      omega
    · have hr₁_eq : r₁ = m := by omega
      rw [hr₁_eq, rmCode_eq_top_of_le le_rfl, euclideanDual_top_eq_bot, Submodule.mem_bot] at hz₁
      exact hz_ne hz₁
  exact (CSSCode.distZ_le (cssCodeOfPair h) hz_mem hz_not_stab).trans_eq hz_norm

private theorem cssCodeOfPair_minDist_eq_zero_of_self {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (h : CSSPair C C) :
    (cssCodeOfPair h).minDist = 0 := by
  rw [CSSCode.minDist_def, CSSCode.distX_def]
  have hemp : {d : ℕ | ∃ x ∈ (cssCodeOfPair h).codeX,
      x ∉ (cssCodeOfPair h).stabX ∧ hammingNorm x = d} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx hxS _
    rw [cssCodeOfPair_codeX] at hx
    rw [cssCodeOfPair_stabX] at hxS
    exact hxS hx
  rw [hemp, Nat.sInf_empty, zero_min]

private theorem isNonDegenerateCSS_cssCodeOfPair_rmCode_of_le {r₁ r₂ m : ℕ}
    (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    IsNonDegenerateCSS (cssCodeOfPair h) := by
  have hr₂_le_r₁ : r₂ ≤ r₁ := le_of_rmCode_le hr₂ h
  rcases eq_or_lt_of_le hr₂_le_r₁ with rfl | hlt
  · have hd0 : (cssCodeOfPair h).minDist = 0 := cssCodeOfPair_minDist_eq_zero_of_self h
    refine ⟨fun x _ _ ↦ ?_, fun z _ _ ↦ ?_⟩ <;> rw [hd0] <;> exact Nat.zero_le _
  · refine ⟨fun x hx hx0 ↦ ?_, fun z hz hz0 ↦ ?_⟩
    · rw [cssCodeOfPair_stabX] at hx
      have hmin : (cssCodeOfPair h).minDist ≤ 2 ^ (m - r₁) :=
        CSSCode.minDist_le_of_distX _ (cssCodeOfPair_rmCode_distX_le hr₁ hlt h)
      have hpow : 2 ^ (m - r₁) ≤ 2 ^ (m - r₂) :=
        Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
      rw [rmCode_def] at hx
      have hx_norm : 2 ^ (m - r₂) ≤ hammingNorm x :=
        TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two hr₂ hx hx0
      omega
    · rw [cssCodeOfPair_stabZ] at hz
      by_cases hr₁_lt : r₁ < m
      · rw [euclideanDual_rmCode hr₁_lt, rmCode_def] at hz
        have hmin : (cssCodeOfPair h).minDist ≤ 2 ^ (r₂ + 1) :=
          CSSCode.minDist_le_of_distZ _ (cssCodeOfPair_rmCode_distZ_le hr₁ hlt h)
        have hpow : 2 ^ (r₂ + 1) ≤ 2 ^ (m - (m - 1 - r₁)) :=
          Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
        have hz_norm : 2 ^ (m - (m - 1 - r₁)) ≤ hammingNorm z :=
          TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega : m - 1 - r₁ ≤ m) hz hz0
        omega
      · have hr₁_eq : r₁ = m := by omega
        rw [hr₁_eq, rmCode_eq_top_of_le le_rfl, euclideanDual_top_eq_bot, Submodule.mem_bot] at hz
        exact absurd hz hz0

/-- Every CSS code constructed from nested binary Reed–Muller codes is non-degenerate. -/
theorem isNonDegenerateCSS_cssCodeOfPair_rmCode {r₁ r₂ m : ℕ}
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    IsNonDegenerateCSS (cssCodeOfPair h) := by
  have h1 : rmCode (min r₁ m) m = rmCode r₁ m := rmCode_min r₁ m
  have h2 : rmCode (min r₂ m) m = rmCode r₂ m := rmCode_min r₂ m
  revert h
  rw [← h1, ← h2]
  intro h'
  exact isNonDegenerateCSS_cssCodeOfPair_rmCode_of_le (Nat.min_le_right r₁ m)
    (Nat.min_le_right r₂ m) h'

/-- Exact quantum minimum distance of `CSS(RM(r₁, m), RM(r₂, m))` when `r₂ < r₁ ≤ m`:
`(cssCodeOfPair h).minDist = min (2 ^ (m - r₁)) (2 ^ (r₂ + 1))`. -/
theorem cssCodeOfPair_rmCode_minDist_eq {r₁ r₂ m : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ < r₁)
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    (cssCodeOfPair h).minDist = min (2 ^ (m - r₁)) (2 ^ (r₂ + 1)) := by
  have hq_pos : 0 < (cssCodeOfPair h).logicalQubits := by
    rw [cssCodeOfPair_logicalQubits]
    have hlt := finrank_rmCode_strictMono hr₂ hr₁
    omega
  rw [cssCodeOfPair_minDist_eq_of_isNonDegenerate h hq_pos
    (isNonDegenerateCSS_cssCodeOfPair_rmCode h), hammingMinDist_rmCode hr₁,
    euclideanDual_rmCode (by omega : r₂ < m), hammingMinDist_rmCode (by omega : m - 1 - r₂ ≤ m)]
  have hexp : m - (m - 1 - r₂) = r₂ + 1 := by omega
  rw [hexp]

private theorem cssRelMinDist_rmCode_le_of_le {r₁ r₂ m : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m)
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    cssRelMinDist (cssCodeOfPair h) ≤ (2 : ℝ) ^ (((1 : ℝ) - (m : ℝ)) / 2) := by
  have hr₂_le_r₁ : r₂ ≤ r₁ := le_of_rmCode_le hr₂ h
  rcases eq_or_lt_of_le hr₂_le_r₁ with rfl | hlt
  · have hd0 : (cssCodeOfPair h).minDist = 0 := cssCodeOfPair_minDist_eq_zero_of_self h
    rw [cssRelMinDist_def, hd0, Nat.cast_zero, zero_div]
    exact Real.rpow_nonneg zero_le_two _
  · have hminX : (cssCodeOfPair h).minDist ≤ 2 ^ (m - r₁) :=
      CSSCode.minDist_le_of_distX _ (cssCodeOfPair_rmCode_distX_le hr₁ hlt h)
    have hminZ : (cssCodeOfPair h).minDist ≤ 2 ^ (r₂ + 1) :=
      CSSCode.minDist_le_of_distZ _ (cssCodeOfPair_rmCode_distZ_le hr₁ hlt h)
    have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      push_cast
      rw [Real.rpow_natCast]
    have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hb₁ : cssRelMinDist (cssCodeOfPair h) ≤ (2 : ℝ) ^ (-(r₁ : ℝ)) := by
      rw [cssRelMinDist_def, hcard, div_le_iff₀ hcard_pos]
      have hcast : ((cssCodeOfPair h).minDist : ℝ) ≤ (2 : ℝ) ^ ((m - r₁ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hminX
      calc ((cssCodeOfPair h).minDist : ℝ) ≤ (2 : ℝ) ^ ((m - r₁ : ℕ) : ℝ) := hcast
        _ = (2 : ℝ) ^ (-(r₁ : ℝ) + (m : ℝ)) := by
            congr 1
            have : ((m - r₁ : ℕ) : ℝ) = (m : ℝ) - (r₁ : ℝ) := Nat.cast_sub hr₁
            linarith
        _ = (2 : ℝ) ^ (-(r₁ : ℝ)) * (2 : ℝ) ^ (m : ℝ) :=
            Real.rpow_add zero_lt_two _ _
    have hb₂ : cssRelMinDist (cssCodeOfPair h) ≤ (2 : ℝ) ^ ((r₂ : ℝ) + 1 - (m : ℝ)) := by
      rw [cssRelMinDist_def, hcard, div_le_iff₀ hcard_pos]
      have hcast : ((cssCodeOfPair h).minDist : ℝ) ≤ (2 : ℝ) ^ ((r₂ + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hminZ
      calc ((cssCodeOfPair h).minDist : ℝ) ≤ (2 : ℝ) ^ ((r₂ + 1 : ℕ) : ℝ) := hcast
        _ = (2 : ℝ) ^ (((r₂ : ℝ) + 1 - (m : ℝ)) + (m : ℝ)) := by
            congr 1
            push_cast
            ring
        _ = (2 : ℝ) ^ ((r₂ : ℝ) + 1 - (m : ℝ)) * (2 : ℝ) ^ (m : ℝ) :=
            Real.rpow_add zero_lt_two _ _
    have hr₂_real : (r₂ : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.mpr hr₂_le_r₁
    have hexp_le : min (-(r₁ : ℝ)) ((r₂ : ℝ) + 1 - (m : ℝ)) ≤ ((1 : ℝ) - (m : ℝ)) / 2 := by
      have h1 := min_le_left (-(r₁ : ℝ)) ((r₂ : ℝ) + 1 - (m : ℝ))
      have h2 := min_le_right (-(r₁ : ℝ)) ((r₂ : ℝ) + 1 - (m : ℝ))
      linarith
    rcases le_total (-(r₁ : ℝ)) ((r₂ : ℝ) + 1 - (m : ℝ)) with hle | hle
    · refine hb₁.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      linarith [min_eq_left hle]
    · refine hb₂.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      linarith [min_eq_right hle]

/-- Quantitative upper bound on the relative minimum distance of any CSS code formed from binary
Reed–Muller codes: `cssRelMinDist (cssCodeOfPair h) ≤ 2 ^ ((1 - m) / 2)`. -/
theorem cssRelMinDist_rmCode_le {r₁ r₂ m : ℕ}
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m)) :
    cssRelMinDist (cssCodeOfPair h) ≤ (2 : ℝ) ^ (((1 : ℝ) - (m : ℝ)) / 2) := by
  have h1 : rmCode (min r₁ m) m = rmCode r₁ m := rmCode_min r₁ m
  have h2 : rmCode (min r₂ m) m = rmCode r₂ m := rmCode_min r₂ m
  revert h
  rw [← h1, ← h2]
  intro h'
  exact cssRelMinDist_rmCode_le_of_le (Nat.min_le_right r₁ m) (Nat.min_le_right r₂ m) h'

/-- Corollary 7: any sequence of CSS codes `CSS(RM(r₁(s), m(s)), RM(r₂(s), m(s)))` with
`m(s) → ∞` has vanishing asymptotic relative minimum distance. -/
theorem tendsto_cssRelMinDist_rmCode_zero {r₁ r₂ m : ℕ → ℕ}
    (h : ∀ s, CSSPair (rmCode (r₁ s) (m s)) (rmCode (r₂ s) (m s)))
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun s ↦ cssRelMinDist (cssCodeOfPair (h s))) atTop (nhds 0) := by
  have hm_real : Tendsto (fun s ↦ (m s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hexp : Tendsto (fun s ↦ ((1 : ℝ) - (m s : ℝ)) / 2) atTop atBot := by
    have hsub : Tendsto (fun s ↦ (1 : ℝ) + -(m s : ℝ)) atTop atBot :=
      tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hm_real)
    have hsub' : Tendsto (fun s ↦ (1 : ℝ) - (m s : ℝ)) atTop atBot := by
      simpa [sub_eq_add_neg] using hsub
    simpa [div_eq_mul_inv] using
      Tendsto.atBot_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hsub'
  have hupper : Tendsto (fun s ↦ (2 : ℝ) ^ (((1 : ℝ) - (m s : ℝ)) / 2)) atTop (nhds 0) := by
    have hlog : Tendsto (fun s ↦ (((1 : ℝ) - (m s : ℝ)) / 2) * Real.log 2) atTop atBot :=
      Tendsto.atBot_mul_const (Real.log_pos one_lt_two) hexp
    have hexp2 : Tendsto (fun s ↦ Real.exp ((((1 : ℝ) - (m s : ℝ)) / 2) * Real.log 2))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlog
    refine hexp2.congr' ?_
    filter_upwards with s
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  refine squeeze_zero (fun s ↦ ?_) (fun s ↦ cssRelMinDist_rmCode_le (h s)) hupper
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Corollary 7 (non-degenerate formulation matching `main-3.tex:190-196`): any sequence of
CSS codes `CSS(RM(r₁(s), m(s)), RM(r₂(s), m(s)))` with `m(s) → ∞` is non-degenerate and has
vanishing asymptotic relative minimum distance. -/
theorem isNonDegenerate_and_tendsto_cssRelMinDist_rmCode_zero {r₁ r₂ m : ℕ → ℕ}
    (h : ∀ s, CSSPair (rmCode (r₁ s) (m s)) (rmCode (r₂ s) (m s)))
    (hm : Tendsto m atTop atTop) :
    (∀ s, IsNonDegenerateCSS (cssCodeOfPair (h s))) ∧
      Tendsto (fun s ↦ cssRelMinDist (cssCodeOfPair (h s))) atTop (nhds 0) :=
  ⟨fun s ↦ isNonDegenerateCSS_cssCodeOfPair_rmCode (h s), tendsto_cssRelMinDist_rmCode_zero h hm⟩

/-- Contradiction formulation of Corollary 7: no sequence of CSS codes built from binary
Reed–Muller codes with `m(s) → ∞` can have a nonzero limiting relative minimum distance. -/
theorem not_nonvanishing_cssRelMinDist_rmCode {r₁ r₂ m : ℕ → ℕ}
    (h : ∀ s, CSSPair (rmCode (r₁ s) (m s)) (rmCode (r₂ s) (m s)))
    (hm : Tendsto m atTop atTop) :
    ¬ ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun s ↦ cssRelMinDist (cssCodeOfPair (h s))) atTop (nhds L) := by
  rintro ⟨L, hL0, hL⟩
  exact hL0 (tendsto_nhds_unique hL (tendsto_cssRelMinDist_rmCode_zero h hm))

end VanishingQuantumDistance

section MaximumRate

/-- For `1 ≤ m` and `r ≤ m`, `rmCode r m` is self-orthogonal (`rmCode r m ≤ (rmCode r m)⊥`) if
and only if `r ≤ (m - 1) / 2`. -/
theorem rmCode_le_euclideanDual_iff {r m : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) :
    rmCode r m ≤ (rmCode r m).euclideanDual ↔ r ≤ (m - 1) / 2 := by
  constructor
  · intro hself
    by_cases hrm : r < m
    · rw [euclideanDual_rmCode hrm] at hself
      have hle := le_of_rmCode_le hr hself
      omega
    · exact absurd hself (rmCode_not_le_euclideanDual_of_le (by omega))
  · intro hr_half
    have hrm : r < m := by omega
    rw [euclideanDual_rmCode hrm]
    exact rmCode_mono (by omega) m

/-- Generalized Lemma 8 (`\label{l:rate}`, `main-3.tex:210-219`): for any binary linear code `C₁`
of length `2 ^ m` and any Reed–Muller subcode `rmCode r₂ m ≤ C₁` forming a CSS-T pair, `1 ≤ m`,
`C₁ ≤ C₁⊥`, and the CSS rate is at most `1 / 2`. -/
theorem cssRate_le_half_of_rmCode {m r₂ : ℕ} {C₁ : LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (h : CSSPair C₁ (rmCode r₂ m))
    (hcsst : IsCSSTPair C₁ (rmCode r₂ m)) :
    1 ≤ m ∧ C₁ ≤ C₁.euclideanDual ∧ cssRate (cssCodeOfPair h) ≤ 1 / 2 := by
  obtain ⟨D, hD_le, hD_sd⟩ := hcsst.2.2 1 (one_mem_rmCode r₂ m)
  have hself :=
    (exists_subcode_isSelfDual_iff
      (TauCeti.shorten C₁.euclideanDual
        (supportSet (1 : (Fin m → ZMod 2) → ZMod 2)))).mp
      ⟨D, hD_le, hD_sd⟩
  rw [TauCeti.euclideanDual_shorten, Submodule.euclideanDual_euclideanDual] at hself
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hev := hself.1
    simp at hev
  have hle_dual : C₁ ≤ C₁.euclideanDual := by
    intro y hy
    have hy_punct : (fun j : supportSet (1 : (Fin m → ZMod 2) → ZMod 2) ↦ y j) ∈
        TauCeti.puncture C₁ (supportSet (1 : (Fin m → ZMod 2) → ZMod 2)) :=
      TauCeti.mem_puncture.mpr ⟨y, hy, fun _ ↦ rfl⟩
    have hy_short := hself.2 hy_punct
    rw [TauCeti.mem_shorten_iff_extend_mem] at hy_short
    have hext : Subtype.val.extend
        (fun j : supportSet (1 : (Fin m → ZMod 2) → ZMod 2) ↦ y j) 0 = y := by
      ext v
      have hv : v ∈ supportSet (1 : (Fin m → ZMod 2) → ZMod 2) := by simp
      exact Subtype.val_injective.extend_apply _ (0 : (Fin m → ZMod 2) → ZMod 2) ⟨v, hv⟩
    rwa [hext] at hy_short
  have hdim_le : Module.finrank (ZMod 2) C₁ ≤ Module.finrank (ZMod 2) C₁.euclideanDual :=
    Submodule.finrank_mono hle_dual
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C₁
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h2dim : 2 * Module.finrank (ZMod 2) C₁ ≤ 2 ^ m := by omega
  have hq_le : (cssCodeOfPair h).logicalQubits ≤ Module.finrank (ZMod 2) C₁ := by
    rw [cssCodeOfPair_logicalQubits]
    exact Nat.sub_le _ _
  refine ⟨hm, hle_dual, ?_⟩
  rw [cssRate_def, hcard, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) (by norm_num : (0 : ℝ) < 2)]
  have hcast : 2 * ((cssCodeOfPair h).logicalQubits : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (by omega : 2 * (cssCodeOfPair h).logicalQubits ≤ 2 ^ m)
  linarith

/-- Strict rate bound in generalized Lemma 8: since `rmCode r₂ m` always
contains the all-ones codeword (`1 ≤ finrank (rmCode r₂ m)`), any CSS-T code
`CSS(C₁, RM(r₂, m))` has rate strictly less than `1 / 2`. -/
theorem cssRate_lt_half_of_rmCode {m r₂ : ℕ} {C₁ : LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (h : CSSPair C₁ (rmCode r₂ m))
    (hcsst : IsCSSTPair C₁ (rmCode r₂ m)) :
    cssRate (cssCodeOfPair h) < 1 / 2 := by
  obtain ⟨_, hle_dual, _⟩ := cssRate_le_half_of_rmCode h hcsst
  have hdim_le : Module.finrank (ZMod 2) C₁ ≤ Module.finrank (ZMod 2) C₁.euclideanDual :=
    Submodule.finrank_mono hle_dual
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C₁
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hdim2_pos : 1 ≤ Module.finrank (ZMod 2) (rmCode r₂ m) := by
    rw [finrank_rmCode]
    have h0 : m.choose 0 ≤ ∑ i ∈ Finset.range (r₂ + 1), m.choose i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ r₂))
    simpa using h0
  have hdim_mono : Module.finrank (ZMod 2) (rmCode r₂ m) ≤ Module.finrank (ZMod 2) C₁ :=
    Submodule.finrank_mono h
  have hq_eq : (cssCodeOfPair h).logicalQubits =
      Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) (rmCode r₂ m) :=
    cssCodeOfPair_logicalQubits h
  rw [cssRate_def, hcard, Nat.cast_pow, Nat.cast_ofNat,
    div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) (by norm_num : (0 : ℝ) < 2)]
  have hcast : 2 * ((cssCodeOfPair h).logicalQubits : ℝ) + 2 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (by omega : 2 * (cssCodeOfPair h).logicalQubits + 2 ≤ 2 ^ m)
  linarith

/-- Reed–Muller specialization of Lemma 8: any CSS-T code formed from binary
Reed–Muller codes `rmCode r₁ m` and `rmCode r₂ m` has `1 ≤ m`, `r₁ ≤ (m - 1) / 2`, and rate at
most `1 / 2`. -/
theorem cssRate_rmCode_le_half {r₁ r₂ m : ℕ}
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m))
    (hcsst : IsCSSTPair (rmCode r₁ m) (rmCode r₂ m)) :
    1 ≤ m ∧ r₁ ≤ (m - 1) / 2 ∧ cssRate (cssCodeOfPair h) ≤ 1 / 2 := by
  obtain ⟨hm, hle_dual, hrate⟩ := cssRate_le_half_of_rmCode h hcsst
  have hr₁ : r₁ ≤ m := by
    by_contra hnot
    exact rmCode_not_le_euclideanDual_of_le (by omega) hle_dual
  exact ⟨hm, (rmCode_le_euclideanDual_iff hm hr₁).mp hle_dual, hrate⟩

/-- Strict rate bound for Reed–Muller CSS-T codes in Lemma 8: any CSS-T code
formed from binary Reed–Muller codes has rate strictly less than `1 / 2`. -/
theorem cssRate_rmCode_lt_half {r₁ r₂ m : ℕ}
    (h : CSSPair (rmCode r₁ m) (rmCode r₂ m))
    (hcsst : IsCSSTPair (rmCode r₁ m) (rmCode r₂ m)) :
    cssRate (cssCodeOfPair h) < 1 / 2 :=
  cssRate_lt_half_of_rmCode h hcsst

/-- Sharpness of Lemma 8: for all `1 ≤ m`,
`CSS(RM((m-1)/2, m), RM(0, m))` is a CSS-T code and its rate tends to `1 / 2` as `m → ∞`. -/
theorem tendsto_cssRate_rmCode_half_optimal :
    (∀ m : ℕ, 1 ≤ m →
      IsCSSTCode (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m))) ∧
      Tendsto (fun m ↦ cssRate (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)))
        atTop (nhds (1 / 2)) := by
  let h : ∀ m : ℕ, CSSPair (rmCode ((m - 1) / 2) m) (rmCode 0 m) :=
    fun m ↦ rmCode_mono (Nat.zero_le ((m - 1) / 2)) m
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · change IsCSSTCode (cssCodeOfPair (h m))
    rw [isCSSTCode_cssCodeOfPair_iff, isCSSTPair_iff_mul_mem_euclideanDual (h m)]
    intro x hx y hy
    rw [euclideanDual_rmCode (by omega : (m - 1) / 2 < m)]
    obtain ⟨p, hp_deg, rfl⟩ := mem_rmCode_iff_exists_totalDegree_le.mp hx
    obtain ⟨q, hq_deg, rfl⟩ := mem_rmCode_iff_exists_totalDegree_le.mp hy
    have hmul_eval :
        (fun v ↦ evalFuncLinearMap (ZMod 2) m p v * evalFuncLinearMap (ZMod 2) m q v) =
          evalFuncLinearMap (ZMod 2) m (p * q) := by
      ext v
      simp [TauCeti.evalFuncLinearMap_apply]
    rw [hmul_eval, mem_rmCode_iff_exists_totalDegree_le]
    exact ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (by omega), rfl⟩
  · have hrate_eq : ∀ m : ℕ,
        cssRate (cssCodeOfPair (h m)) =
          codeRate (rmCode ((m - 1) / 2) m) - codeRate (rmCode 0 m) := by
      intro m
      rw [cssRate_def, cssCodeOfPair_logicalQubits, codeRate_def, codeRate_def]
      have hle : Module.finrank (ZMod 2) (rmCode 0 m) ≤
          Module.finrank (ZMod 2) (rmCode ((m - 1) / 2) m) :=
        Submodule.finrank_mono (h m)
      rw [Nat.cast_sub hle, sub_div]
    change Tendsto (fun m ↦ cssRate (cssCodeOfPair (h m))) atTop (nhds (1 / 2))
    simp_rw [hrate_eq]
    have h0_seq : Tendsto (fun m : ℕ ↦ ((((0 : ℤ) : ℝ) / Real.sqrt (m : ℝ) : ℝ) : EReal))
        atTop (nhds (0 : EReal)) := by
      simp
    have h1 := tendsto_codeRate_rmCode_half_sub_ne_zero_iff (t := fun _ ↦ (0 : ℤ)) h0_seq
    have h1' : Tendsto (fun m : ℕ ↦ codeRate (rmCode ((m - 1) / 2) m)) atTop (nhds (1 / 2)) := by
      have h1a := h1.1
      rw [mul_zero, stdNormalCDFEReal_zero] at h1a
      refine h1a.congr fun m ↦ ?_
      congr 2
      omega
    have h2 : Tendsto (fun m : ℕ ↦ codeRate (rmCode 0 m)) atTop (nhds 0) := by
      have h2_eq : (fun m : ℕ ↦ codeRate (rmCode 0 m)) = fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹ := by
        ext m
        rw [codeRate_rmCode]
        simp
      rw [h2_eq]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h1'.sub h2

end MaximumRate

end Papers.arxiv_2305_06423

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.BaseFieldAugmentation

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Cyclic Constant-Dimension Subspace Codes of Minimum Distance $2k$

This module formalizes Section 3 (Theorem 3.11 and Example 3.12) of Li, Liu, and Mesnager
(`arXiv:2305.13913v1`), building directly on `BaseFieldAugmentation`:

1. **Exponent sets, non-colliding parameters, and distinctness (Theorem 3.11)**:
   `oddAugExpSet`, `quarterOddAugExpSet`, `AugGoodParam`, `natCard_augGoodParam`, and
   `augSidonSubspace_injective`, establishing that distinct parameter pairs
   $(\delta_1, l_1) \neq (\delta_2, l_2)$ yield distinct $(k + 1)$-dimensional augmented Sidon
   subspaces $U_{\delta_1, l_1} \neq U_{\delta_2, l_2}$, and counting the
   $q^k - \frac{q^k - 1}{q - 1}$ parameters $\delta \notin \{-v^{q - 1} \mid v \in E^\times\}$
   that are collision-free across distinct exponents.
2. **Cross-orbit intersection bounds (Theorem 3.11)**:
   `disjoint_augSidonCore`, `finrank_inf_cyclicShift_augSidonCore_le_one`,
   `isInternalDirectSum3_baseField_sup_mul`, and `finrank_inf_cyclicShift_augSidonSubspace_le_one`,
   proving $\dim_F(U_{\delta_1, l_1} \cap \alpha U_{\delta_2, l_2}) \le 1$ for all
   $\alpha \in K^\times$ whenever $l_1 \neq l_2 \to \delta_1 = \delta_2 \to
   \forall v \neq 0,\, v^q + \delta_1 v \neq 0$.
3. **Multi-orbit cyclic subspace codes (Theorem 3.11 and Example 3.12)**:
   `theorem3_11_of_subset`, `theorem3_11`, `exists_theorem3_11_code`,
   `theorem3_11_le_maxCodeCard`, and `example3_12`.

## Main declarations

* `Papers.arxiv_2305_13913.oddAugExpSet`,
  `Papers.arxiv_2305_13913.quarterOddAugExpSet`,
  `Papers.arxiv_2305_13913.AugGoodParam`,
  `Papers.arxiv_2305_13913.natCard_augGoodParam`,
  `Papers.arxiv_2305_13913.augSidonSubspace_injective`: exponent sets, non-colliding parameters,
  and subspace injectivity.
* `Papers.arxiv_2305_13913.disjoint_augSidonCore`,
  `Papers.arxiv_2305_13913.finrank_inf_cyclicShift_augSidonCore_le_one`,
  `Papers.arxiv_2305_13913.isInternalDirectSum3_baseField_sup_mul`,
  `Papers.arxiv_2305_13913.finrank_inf_cyclicShift_augSidonSubspace_le_one`: cross-orbit bounds.
* `Papers.arxiv_2305_13913.theorem3_11_of_subset`,
  `Papers.arxiv_2305_13913.theorem3_11`,
  `Papers.arxiv_2305_13913.exists_theorem3_11_code`,
  `Papers.arxiv_2305_13913.theorem3_11_le_maxCodeCard`,
  `Papers.arxiv_2305_13913.example3_12`: cyclic constant-dimension-$(k + 1)$ subspace codes
  with minimum subspace distance $2k$ and concrete parameter instantiations.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * Theorem 3.11: `oddAugExpSet`, `quarterOddAugExpSet`, `AugGoodParam`,
    `natCard_augGoodParam`, `augSidonSubspace_injective`, `disjoint_augSidonCore`,
    `finrank_inf_cyclicShift_augSidonCore_le_one`, `isInternalDirectSum3_baseField_sup_mul`,
    `finrank_inf_cyclicShift_augSidonSubspace_le_one`, `theorem3_11_of_subset`, `theorem3_11`,
    `exists_theorem3_11_code`, `theorem3_11_le_maxCodeCard`.
  * Example 3.12 (`lines 510–512`): `example3_12`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section MultiOrbitConstruction

private lemma frobenius_natCard_mul {E : Type*} [Field E] (q : ℕ) (u v : E) :
    (u * v) ^ q = u ^ q * v ^ q := mul_pow u v q

/-- Canonical odd-exponent index set
$\{l \in [3, \lfloor (r + 1)/2 \rfloor - 1] \mid l \text{ odd}\}$ ensuring $3 \le l$, $2l < r$,
and $l_1 + 1 \neq l_2$. -/
def oddAugExpSet (r : ℕ) : Finset ℕ :=
  (Finset.Icc 3 ((r + 1) / 2 - 1)).filter Odd

/-- Quarter-bound odd-exponent index set
$\{l \in [3, \lceil r/4 \rceil - 1] \mid l \text{ odd}\}$. -/
def quarterOddAugExpSet (r : ℕ) : Finset ℕ :=
  (Finset.Icc 3 ((r + 3) / 4 - 1)).filter Odd

/-- Every exponent $l \in \mathrm{oddAugExpSet}(r)$ satisfies $3 \le l$ and $2l < r$. -/
lemma mem_oddAugExpSet_bounds {r l : ℕ} (hl : l ∈ oddAugExpSet r) : 3 ≤ l ∧ 2 * l < r := by
  simp only [oddAugExpSet, Finset.mem_filter, Finset.mem_Icc] at hl
  omega

/-- No two elements of `oddAugExpSet r` are consecutive integers. -/
lemma oddAugExpSet_add_one_ne {r l₁ l₂ : ℕ}
    (hl₁ : l₁ ∈ oddAugExpSet r) (hl₂ : l₂ ∈ oddAugExpSet r) : l₁ + 1 ≠ l₂ := by
  simp only [oddAugExpSet, Finset.mem_filter] at hl₁ hl₂
  rcases hl₁.2 with ⟨k₁, hk₁⟩
  rcases hl₂.2 with ⟨k₂, hk₂⟩
  omega

/-- For $r \ge 7$, $3 \in \mathrm{oddAugExpSet}(r)$. -/
lemma three_mem_oddAugExpSet {r : ℕ} (hr : 7 ≤ r) : 3 ∈ oddAugExpSet r := by
  simp only [oddAugExpSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, ⟨1, rfl⟩⟩

/-- For $r \ge 7$, `oddAugExpSet r` is nonempty. -/
lemma oddAugExpSet_nonempty {r : ℕ} (hr : 7 ≤ r) : (oddAugExpSet r).Nonempty :=
  ⟨3, three_mem_oddAugExpSet hr⟩

/-- `quarterOddAugExpSet r` is a subset of `oddAugExpSet r`. -/
lemma quarterOddAugExpSet_subset_oddAugExpSet (r : ℕ) :
    quarterOddAugExpSet r ⊆ oddAugExpSet r := by
  intro l hl
  simp only [quarterOddAugExpSet, oddAugExpSet, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
  exact ⟨⟨hl.1.1, by omega⟩, hl.2⟩

/-- For $r \ge 13$, $3 \in \mathrm{quarterOddAugExpSet}(r)$. -/
lemma three_mem_quarterOddAugExpSet {r : ℕ} (hr : 13 ≤ r) : 3 ∈ quarterOddAugExpSet r := by
  simp only [quarterOddAugExpSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, ⟨1, rfl⟩⟩

/-- For $r \ge 13$, `quarterOddAugExpSet r` is nonempty. -/
lemma quarterOddAugExpSet_nonempty {r : ℕ} (hr : 13 ≤ r) : (quarterOddAugExpSet r).Nonempty :=
  ⟨3, three_mem_quarterOddAugExpSet hr⟩

/-- Parameters $\delta \in E$ for which $v^q + \delta v = 0$ has no nonzero root $v \in E$
(equivalently, $\delta \notin \{-v^{q - 1} \mid v \in E^\times\}$). -/
def AugGoodParam (F E : Type*) [Field E] : Type _ :=
  {δ : E // ∀ v : E, v ≠ 0 → v ^ Nat.card F + δ * v ≠ 0}

/-- Exact cardinality $q^k - \frac{q^k - 1}{q - 1}$ of collision-free parameters
`AugGoodParam F E`. -/
theorem natCard_augGoodParam (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] :
    Nat.card (AugGoodParam F E) =
      Nat.card F ^ Module.finrank F E -
        (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1) := by
  classical
  let bad : Set E := {δ : E | ∃ v : E, v ≠ 0 ∧ v ^ Nat.card F + δ * v = 0}
  have hcompl : AugGoodParam F E ≃ ↑(badᶜ) :=
    Equiv.subtypeEquivRight fun δ ↦ by simp [bad]
  have hsum : Nat.card bad + Nat.card (AugGoodParam F E) = Nat.card E := by
    rw [Nat.card_congr hcompl, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl bad)
  have hq_gt1 : 1 < Nat.card F := Finite.one_lt_card
  have hq_pos : 0 < Nat.card F := by omega
  have hbad_eq : Nat.card bad = Nat.card (powUnitsSubgroup (Nat.card F) E) := by
    let φ : powUnitsSubgroup (Nat.card F) E → bad := fun u ↦
      ⟨-(u.1 : E), by
        rcases u.2 with ⟨v, hv⟩
        refine ⟨(v : E), Units.ne_zero v, ?_⟩
        have hpow : (v : E) ^ Nat.card F = (v : E) ^ (Nat.card F - 1) * (v : E) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.card F), pow_succ]
        have hu_val : (u.1 : E) = (v : E) ^ (Nat.card F - 1) := by
          simpa using (congrArg Units.val hv).symm
        rw [hpow, hu_val]
        ring⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun u₁ u₂ h ↦ ?_, fun ⟨δ, v, hv0, hv_eq⟩ ↦ ?_⟩
      · exact Subtype.ext (Units.ext (neg_inj.mp (congrArg Subtype.val h)))
      · let vu : Eˣ := Units.mk0 v hv0
        refine ⟨⟨vu ^ (Nat.card F - 1), ⟨vu, rfl⟩⟩, Subtype.ext ?_⟩
        have hpow : v ^ Nat.card F = v ^ (Nat.card F - 1) * v := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.card F), pow_succ]
        have hmul0 : (v ^ (Nat.card F - 1) + δ) * v = 0 := by
          calc (v ^ (Nat.card F - 1) + δ) * v = v ^ (Nat.card F - 1) * v + δ * v := by ring
            _ = v ^ Nat.card F + δ * v := by rw [← hpow]
            _ = 0 := hv_eq
        have hneg : -(v ^ (Nat.card F - 1)) = δ :=
          neg_eq_iff_add_eq_zero.mpr ((mul_eq_zero.mp hmul0).resolve_right hv0)
        simpa [φ, vu] using hneg
    exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  have hpow_card : Nat.card (powUnitsSubgroup (Nat.card F) E) =
      (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1) := by
    let f : Eˣ →* Eˣ := powMonoidHom (Nat.card F - 1)
    have hker_eq : f.ker = (Units.map (algebraMap F E).toMonoidHom).range := by
      ext u
      simp only [MonoidHom.mem_ker, f, powMonoidHom_apply, MonoidHom.mem_range]
      constructor
      · intro hu
        have hu_val : (u : E) ^ (Nat.card F - 1) = 1 := congrArg Units.val hu
        have hfrob : (u : E) ^ Nat.card F = (u : E) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.card F), pow_succ]
          rw [hu_val, one_mul]
        rcases (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
          (K := F) (L := E) (u : E)).mp hfrob with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          rintro rfl
          rw [map_zero] at hr
          exact Units.ne_zero u hr.symm
        exact ⟨Units.mk0 r hr0, Units.ext hr⟩
      · rintro ⟨r, rfl⟩
        apply Units.ext
        have hfrob : (algebraMap F E (r : F)) ^ Nat.card F = algebraMap F E (r : F) :=
          (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
            (K := F) (L := E) (algebraMap F E (r : F))).mpr ⟨(r : F), rfl⟩
        have hpow : (algebraMap F E (r : F)) ^ Nat.card F =
            (algebraMap F E (r : F)) ^ (Nat.card F - 1) * algebraMap F E (r : F) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.card F), pow_succ]
        apply mul_right_cancel₀ ((map_ne_zero (algebraMap F E)).mpr r.ne_zero)
        change (algebraMap F E (r : F)) ^ (Nat.card F - 1) * algebraMap F E (r : F) =
          1 * algebraMap F E (r : F)
        rw [← hpow, hfrob, one_mul]
    have hker_card : Nat.card f.ker = Nat.card F - 1 := by
      rw [hker_eq]
      have hinj : Function.Injective (Units.map (algebraMap F E).toMonoidHom) :=
        fun r₁ r₂ h ↦ Units.ext ((algebraMap F E).injective (congrArg Units.val h))
      have heq : Fˣ ≃ (Units.map (algebraMap F E).toMonoidHom).range :=
        Equiv.ofInjective _ hinj
      rw [← Nat.card_congr heq, Nat.card_units]
    have hmul : Nat.card f.range * (Nat.card F - 1) =
        Nat.card F ^ Module.finrank F E - 1 := by
      have hlag := Subgroup.card_mul_index f.ker
      have hidx : f.ker.index = Nat.card f.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
      rw [hker_card, hidx, Nat.card_units,
        Module.natCard_eq_pow_finrank (K := F) (V := E), mul_comm] at hlag
      exact hlag
    exact Nat.eq_div_of_mul_eq_left (by omega) hmul
  rw [hbad_eq, hpow_card, Module.natCard_eq_pow_finrank (K := F) (V := E)] at hsum
  omega

variable {F : Type*} [Field F] [Finite F] {K : Type*} [Field K] [Algebra F K]

/-- Distinct parameter pairs $(\delta_1, l_1) \neq (\delta_2, l_2)$ produce distinct augmented
subspaces $U_{\delta_1, l_1} \neq U_{\delta_2, l_2}$ when $[E : F] \ge 2$. -/
theorem augSidonSubspace_injective [Finite K] {E : IntermediateField F K}
    (hk : 2 ≤ Module.finrank F E) {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    {δ₁ δ₂ : E} {l₁ l₂ : ℕ} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L)
    (heq : augSidonSubspace E γ δ₁ l₁ = augSidonSubspace E γ δ₂ l₂) :
    (δ₁, l₁) = (δ₂, l₂) := by
  let _ : Finite E := Subtype.finite
  by_contra hne
  obtain ⟨hl₁_ge, hl₁_lt⟩ := hL1 l₁ hl₁
  obtain ⟨hl₂_ge, hl₂_lt⟩ := hL1 l₂ hl₂
  obtain ⟨u₀, _, hu₀_frob⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  have hu₀_sub : u₀ ^ Nat.card F - u₀ ≠ 0 := sub_ne_zero.mpr hu₀_frob
  have h1_mem : augSidonElem F E γ δ₁ l₁ 1 ∈ augSidonSubspace E γ δ₂ l₂ := by
    rw [← heq]
    exact Submodule.mem_sup_right ⟨1, rfl⟩
  rcases mem_augSidonSubspace.mp h1_mem with ⟨a, v, hv⟩
  by_cases hl_eq : l₁ = l₂
  · subst hl_eq
    have hδ : δ₁ ≠ δ₂ := fun h ↦ hne (Prod.ext h rfl)
    have h0 : algebraMap E K (algebraMap F E a) + algebraMap E K (v - 1) * γ ^ 1 +
        algebraMap E K ((v ^ Nat.card F + δ₂ * v) - (1 ^ Nat.card F + δ₁ * 1)) * γ ^ l₁ =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 + algebraMap E K 0 * γ ^ l₁ := by
      simp only [map_zero, zero_mul, zero_add, pow_one, map_sub, sub_mul,
        ← IsScalarTower.algebraMap_apply]
      simp only [augSidonElem_apply] at hv
      linear_combination hv
    obtain ⟨_, hv1, hU⟩ :=
      eq_of_linear_three_powers_eq hlin Nat.one_pos (by omega) (by omega) h0
    have hv_eq_one : v = 1 := sub_eq_zero.mp hv1
    have hU_eq : v ^ Nat.card F + δ₂ * v = 1 ^ Nat.card F + δ₁ * 1 := sub_eq_zero.mp hU
    rw [hv_eq_one, mul_one, mul_one] at hU_eq
    exact hδ (add_left_cancel hU_eq).symm
  · have h0 : algebraMap E K (algebraMap F E a) + algebraMap E K (v - 1) * γ +
        algebraMap E K 0 * γ ^ 2 +
        algebraMap E K (-(1 ^ Nat.card F + δ₁ * 1)) * γ ^ l₁ +
        algebraMap E K (v ^ Nat.card F + δ₂ * v) * γ ^ l₂ +
        algebraMap E K 0 * γ ^ (l₁ + 1) +
        algebraMap E K 0 * γ ^ (l₂ + 1) +
        algebraMap E K 0 * γ ^ (l₁ + l₂) = 0 := by
      simp only [map_zero, zero_mul, add_zero, map_sub, map_neg, sub_mul, neg_mul,
        ← IsScalarTower.algebraMap_apply]
      simp only [augSidonElem_apply] at hv
      linear_combination hv
    obtain ⟨_, hv1, _, hδ₁_eq, hδ₂_eq, _, _, _⟩ := eq_zero_of_linear_six_powers_eq hlin
      hl₁_ge hl₂_ge hl_eq (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0
    have hv_eq_one : v = 1 := sub_eq_zero.mp hv1
    have hδ₁_neg_one : δ₁ = -1 := by
      have h1 : 1 ^ Nat.card F + δ₁ * 1 = 0 := neg_eq_zero.mp hδ₁_eq
      simp only [one_pow, mul_one] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hu₀_mem : augSidonElem F E γ δ₁ l₁ u₀ ∈ augSidonSubspace E γ δ₂ l₂ := by
      rw [← heq]
      exact Submodule.mem_sup_right ⟨u₀, rfl⟩
    rcases mem_augSidonSubspace.mp hu₀_mem with ⟨a', w, hw⟩
    have h0' : algebraMap E K (algebraMap F E a') + algebraMap E K (w - u₀) * γ +
        algebraMap E K 0 * γ ^ 2 +
        algebraMap E K (-(u₀ ^ Nat.card F + δ₁ * u₀)) * γ ^ l₁ +
        algebraMap E K (w ^ Nat.card F + δ₂ * w) * γ ^ l₂ +
        algebraMap E K 0 * γ ^ (l₁ + 1) +
        algebraMap E K 0 * γ ^ (l₂ + 1) +
        algebraMap E K 0 * γ ^ (l₁ + l₂) = 0 := by
      simp only [map_zero, zero_mul, add_zero, map_sub, map_neg, sub_mul, neg_mul,
        ← IsScalarTower.algebraMap_apply]
      simp only [augSidonElem_apply] at hw
      linear_combination hw
    obtain ⟨_, _, _, hu₀_eq, _, _, _, _⟩ := eq_zero_of_linear_six_powers_eq hlin
      hl₁_ge hl₂_ge hl_eq (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0'
    have hu₀_zero : u₀ ^ Nat.card F + δ₁ * u₀ = 0 := neg_eq_zero.mp hu₀_eq
    rw [hδ₁_neg_one, neg_one_mul, ← sub_eq_add_neg] at hu₀_zero
    exact hu₀_sub hu₀_zero

/-- Distinct parameter pairs $(\delta_1, l_1) \neq (\delta_2, l_2)$ produce disjoint core
subspaces $U'_{\delta_1, l_1} \cap U'_{\delta_2, l_2} = \{0\}$ whenever
$l_1 \neq l_2 \to \delta_1 = \delta_2 \to \forall v \neq 0,\, v^q + \delta_1 v \neq 0$. -/
theorem disjoint_augSidonCore {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    {δ₁ δ₂ : E} {l₁ l₂ : ℕ} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L)
    (hne : (δ₁, l₁) ≠ (δ₂, l₂))
    (hcol : l₁ ≠ l₂ → δ₁ = δ₂ → ∀ v : E, v ≠ 0 → v ^ Nat.card F + δ₁ * v ≠ 0) :
    Disjoint (augSidonCore E γ δ₁ l₁) (augSidonCore E γ δ₂ l₂) := by
  obtain ⟨hl₁_ge, hl₁_lt⟩ := hL1 l₁ hl₁
  obtain ⟨hl₂_ge, hl₂_lt⟩ := hL1 l₂ hl₂
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  by_cases hl_eq : l₁ = l₂
  · subst hl_eq
    have hδ : δ₁ ≠ δ₂ := fun h ↦ hne (Prod.ext h rfl)
    have h0 : algebraMap E K 0 + algebraMap E K (u - v) * γ ^ 1 +
        algebraMap E K ((u ^ Nat.card F + δ₁ * u) - (v ^ Nat.card F + δ₂ * v)) * γ ^ l₁ =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 + algebraMap E K 0 * γ ^ l₁ := by
      simp only [map_zero, zero_mul, zero_add, pow_one, map_sub, sub_mul]
      simp only [augSidonElem_apply] at hu hv
      linear_combination hu.trans hv.symm
    obtain ⟨_, huv, hU⟩ :=
      eq_of_linear_three_powers_eq hlin Nat.one_pos (by omega) (by omega) h0
    have huv_eq : u = v := sub_eq_zero.mp huv
    have hU_eq : u ^ Nat.card F + δ₁ * u = v ^ Nat.card F + δ₂ * v := sub_eq_zero.mp hU
    rw [← huv_eq] at hU_eq
    have hmul0 : (δ₁ - δ₂) * u = 0 := by linear_combination add_left_cancel hU_eq
    have hu0 : u = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hδ)
    rw [Submodule.mem_bot, ← hu, hu0]
    exact augSidonElem_zero E γ δ₁ l₁
  · have h0 : algebraMap E K 0 + algebraMap E K (u - v) * γ +
        algebraMap E K 0 * γ ^ 2 +
        algebraMap E K (u ^ Nat.card F + δ₁ * u) * γ ^ l₁ +
        algebraMap E K (-(v ^ Nat.card F + δ₂ * v)) * γ ^ l₂ +
        algebraMap E K 0 * γ ^ (l₁ + 1) +
        algebraMap E K 0 * γ ^ (l₂ + 1) +
        algebraMap E K 0 * γ ^ (l₁ + l₂) = 0 := by
      simp only [map_zero, zero_mul, zero_add, add_zero, map_sub, map_neg, sub_mul, neg_mul]
      simp only [augSidonElem_apply] at hu hv
      linear_combination hu.trans hv.symm
    obtain ⟨_, huv, _, hU0, hV0_neg, _, _, _⟩ := eq_zero_of_linear_six_powers_eq hlin
      hl₁_ge hl₂_ge hl_eq (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0
    have huv_eq : u = v := sub_eq_zero.mp huv
    have hV0 : v ^ Nat.card F + δ₂ * v = 0 := neg_eq_zero.mp hV0_neg
    rw [← huv_eq] at hV0
    by_cases hu0 : u = 0
    · rw [Submodule.mem_bot, ← hu, hu0]
      exact augSidonElem_zero E γ δ₁ l₁
    · have hmul0 : (δ₁ - δ₂) * u = 0 := by linear_combination hU0 - hV0
      have hδ_eq : δ₁ = δ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hu0)
      exact False.elim (hcol hl_eq hδ_eq u hu0 hU0)

/-- For $(\delta_1, l_1) \neq (\delta_2, l_2)$ and any $\alpha \in K^\times$,
$\dim_F(U'_{\delta_1, l_1} \cap \alpha U'_{\delta_2, l_2}) \le 1$. -/
theorem finrank_inf_cyclicShift_augSidonCore_le_one [Finite K]
    {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    {δ₁ δ₂ : E} {l₁ l₂ : ℕ} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L)
    (hne : (δ₁, l₁) ≠ (δ₂, l₂)) :
    ∀ α : Kˣ, Module.finrank F ↥(augSidonCore E γ δ₁ l₁ ⊓
      cyclicShift (α : K) (augSidonCore E γ δ₂ l₂)) ≤ 1 := by
  obtain ⟨hl₁_ge, hl₁_lt⟩ := hL1 l₁ hl₁
  obtain ⟨hl₂_ge, hl₂_lt⟩ := hL1 l₂ hl₂
  rw [finrank_inf_cyclicShift_le_one_iff]
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hx₁ hx₂ hy₁ hy₂ hprod
  have hu₁ : u₁ ≠ 0 :=
    fun h ↦ hx₁ ((augSidonElem_eq_zero_iff hlin (by omega) (by omega) δ₁ u₁).mpr h)
  have hu₂ : u₂ ≠ 0 :=
    fun h ↦ hx₂ ((augSidonElem_eq_zero_iff hlin (by omega) (by omega) δ₁ u₂).mpr h)
  have hv₁ : v₁ ≠ 0 :=
    fun h ↦ hy₁ ((augSidonElem_eq_zero_iff hlin (by omega) (by omega) δ₂ v₁).mpr h)
  have hv₂ : v₂ ≠ 0 :=
    fun h ↦ hy₂ ((augSidonElem_eq_zero_iff hlin (by omega) (by omega) δ₂ v₂).mpr h)
  set q := Nat.card F
  set U₁ := u₁ ^ q + δ₁ * u₁
  set U₂ := u₂ ^ q + δ₁ * u₂
  set V₁ := v₁ ^ q + δ₂ * v₁
  set V₂ := v₂ ^ q + δ₂ * v₂
  have hmul1 : augSidonElem F E γ δ₁ l₁ u₁ * augSidonElem F E γ δ₂ l₂ v₁ =
      algebraMap E K (u₁ * v₁) * γ ^ 2 +
        algebraMap E K (u₁ * V₁) * γ ^ (l₂ + 1) +
        algebraMap E K (v₁ * U₁) * γ ^ (l₁ + 1) +
        algebraMap E K (U₁ * V₁) * γ ^ (l₁ + l₂) := by
    simp only [augSidonElem_apply, U₁, V₁, map_mul, map_add, pow_succ, pow_add]
    ring
  have hmul2 : augSidonElem F E γ δ₁ l₁ u₂ * augSidonElem F E γ δ₂ l₂ v₂ =
      algebraMap E K (u₂ * v₂) * γ ^ 2 +
        algebraMap E K (u₂ * V₂) * γ ^ (l₂ + 1) +
        algebraMap E K (v₂ * U₂) * γ ^ (l₁ + 1) +
        algebraMap E K (U₂ * V₂) * γ ^ (l₁ + l₂) := by
    simp only [augSidonElem_apply, U₂, V₂, map_mul, map_add, pow_succ, pow_add]
    ring
  by_cases hl_eq : l₁ = l₂
  · subst hl_eq
    have hδ : δ₁ ≠ δ₂ := fun h ↦ hne (Prod.ext h rfl)
    have h0 : algebraMap E K 0 + algebraMap E K 0 * γ +
        algebraMap E K (u₁ * v₁ - u₂ * v₂) * γ ^ 2 +
        algebraMap E K 0 * γ ^ l₁ +
        algebraMap E K (u₁ * V₁ + v₁ * U₁ - (u₂ * V₂ + v₂ * U₂)) * γ ^ (l₁ + 1) +
        algebraMap E K (U₁ * V₁ - U₂ * V₂) * γ ^ (2 * l₁) = 0 := by
      simp only [map_zero, zero_mul, zero_add, map_sub, map_add, sub_mul, add_mul, two_mul]
      linear_combination hmul1.symm.trans (hprod.trans hmul2)
    obtain ⟨_, _, h2, _, hl1_eq, h2l_eq⟩ :=
      eq_zero_of_linear_five_powers_same_eq hlin hl₁_ge hl₁_lt h0
    have huv12 : u₁ * v₁ = u₂ * v₂ := sub_eq_zero.mp h2
    have hfrob_sum : u₁ * v₁ ^ q + v₁ * u₁ ^ q = u₂ * v₂ ^ q + v₂ * u₂ ^ q := by
      have hcross := sub_eq_zero.mp hl1_eq
      dsimp only [U₁, U₂, V₁, V₂] at hcross
      linear_combination hcross - (δ₁ + δ₂) * huv12
    have hdet : δ₂ * (v₁ * u₁ ^ q) + δ₁ * (u₁ * v₁ ^ q) =
        δ₂ * (v₂ * u₂ ^ q) + δ₁ * (u₂ * v₂ ^ q) := by
      have htop := sub_eq_zero.mp h2l_eq
      dsimp only [U₁, U₂, V₁, V₂] at htop
      have hfq : u₁ ^ q * v₁ ^ q = u₂ ^ q * v₂ ^ q := by
        rw [← frobenius_natCard_mul, huv12, frobenius_natCard_mul]
      linear_combination htop - hfq - (δ₁ * δ₂) * huv12
    have hfrob_uv : u₁ * v₁ ^ q = u₂ * v₂ ^ q := by
      have hmul_det : (δ₁ - δ₂) * (u₁ * v₁ ^ q) = (δ₁ - δ₂) * (u₂ * v₂ ^ q) := by
        linear_combination hdet - δ₂ * hfrob_sum
      exact mul_left_cancel₀ (sub_ne_zero.mpr hδ) hmul_det
    obtain ⟨r, hr1, hr2⟩ := exists_units_smul_of_mul_and_frobenius_mul_eq
      hu₁ hu₂ hv₁ hv₂ huv12 hfrob_uv rfl
    refine ⟨(span_singleton_eq_iff_exists_units_smul hx₂).mpr ⟨r, ?_⟩,
      (span_singleton_eq_iff_exists_units_smul hy₂).mpr ⟨r⁻¹, ?_⟩⟩
    · rw [Units.smul_def, ← augSidonElem_smul, hr1]
    · rw [Units.smul_def, Units.val_inv_eq_inv_val, ← augSidonElem_smul, hr2]
  · have h0 : algebraMap E K 0 + algebraMap E K 0 * γ +
        algebraMap E K (u₁ * v₁ - u₂ * v₂) * γ ^ 2 +
        algebraMap E K 0 * γ ^ l₁ +
        algebraMap E K 0 * γ ^ l₂ +
        algebraMap E K (v₁ * U₁ - v₂ * U₂) * γ ^ (l₁ + 1) +
        algebraMap E K (u₁ * V₁ - u₂ * V₂) * γ ^ (l₂ + 1) +
        algebraMap E K (U₁ * V₁ - U₂ * V₂) * γ ^ (l₁ + l₂) = 0 := by
      simp only [map_zero, zero_mul, zero_add, add_zero, map_sub, sub_mul]
      linear_combination hmul1.symm.trans (hprod.trans hmul2)
    obtain ⟨_, _, h2, _, _, _, hl2_eq, _⟩ := eq_zero_of_linear_six_powers_eq hlin hl₁_ge hl₂_ge
      hl_eq (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0
    have huv12 : u₁ * v₁ = u₂ * v₂ := sub_eq_zero.mp h2
    have hfrob_uv : u₁ * v₁ ^ q = u₂ * v₂ ^ q := by
      have hcross := sub_eq_zero.mp hl2_eq
      dsimp only [V₁, V₂] at hcross
      linear_combination hcross - δ₂ * huv12
    obtain ⟨r, hr1, hr2⟩ := exists_units_smul_of_mul_and_frobenius_mul_eq
      hu₁ hu₂ hv₁ hv₂ huv12 hfrob_uv rfl
    refine ⟨(span_singleton_eq_iff_exists_units_smul hx₂).mpr ⟨r, ?_⟩,
      (span_singleton_eq_iff_exists_units_smul hy₂).mpr ⟨r⁻¹, ?_⟩⟩
    · rw [Units.smul_def, ← augSidonElem_smul, hr1]
    · rw [Units.smul_def, Units.val_inv_eq_inv_val, ← augSidonElem_smul, hr2]

private lemma mem_augSidonCore_mul_augSidonCore (E : IntermediateField F K) (γ : K)
    (δ₁ δ₂ : E) (l₁ l₂ : ℕ) {z : K}
    (hz : z ∈ augSidonCore E γ δ₁ l₁ * augSidonCore E γ δ₂ l₂) :
    ∃ c₂ c₁ c₁' c₀ : E,
      z = algebraMap E K c₂ * γ ^ 2 + algebraMap E K c₁ * γ ^ (l₂ + 1) +
        algebraMap E K c₁' * γ ^ (l₁ + 1) + algebraMap E K c₀ * γ ^ (l₁ + l₂) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨u * v, u * (v ^ Nat.card F + δ₂ * v), v * (u ^ Nat.card F + δ₁ * u),
      (u ^ Nat.card F + δ₁ * u) * (v ^ Nat.card F + δ₂ * v), ?_⟩
    simp only [augSidonElem_apply, map_mul, map_add, pow_succ, pow_add]
    ring
  · rintro z₁ z₂ ⟨c₂, c₁, c₁', c₀, rfl⟩ ⟨d₂, d₁, d₁', d₀, rfl⟩
    refine ⟨c₂ + d₂, c₁ + d₁, c₁' + d₁', c₀ + d₀, ?_⟩
    simp only [map_add, add_mul]
    ring

/-- Internal direct sum $F \oplus (U'_{\delta_1, l_1} + U'_{\delta_2, l_2}) \oplus
(U'_{\delta_1, l_1} U'_{\delta_2, l_2})$ for parameters $(\delta_1, l_1), (\delta_2, l_2)$. -/
theorem isInternalDirectSum3_baseField_sup_mul {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    {δ₁ δ₂ : E} {l₁ l₂ : ℕ} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) :
    IsInternalDirectSum3 (baseFieldSubmodule F K)
      (augSidonCore E γ δ₁ l₁ ⊔ augSidonCore E γ δ₂ l₂)
      (augSidonCore E γ δ₁ l₁ * augSidonCore E γ δ₂ l₂) := by
  obtain ⟨hl₁_ge, hl₁_lt⟩ := hL1 l₁ hl₁
  obtain ⟨hl₂_ge, hl₂_lt⟩ := hL1 l₂ hl₂
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro z ⟨⟨a, rfl⟩, hz_sup⟩
    simp only [Algebra.linearMap_apply] at hz_sup ⊢
    rcases Submodule.mem_sup.mp hz_sup with ⟨y, hy, w, hw, hsum⟩
    rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    rcases mem_augSidonCore_mul_augSidonCore E γ δ₁ δ₂ l₁ l₂ hw with ⟨c₂, c₁, c₁', c₀, rfl⟩
    by_cases hl_eq : l₁ = l₂
    · subst hl_eq
      have h0 : algebraMap E K (algebraMap F E a) + algebraMap E K (-(u + v)) * γ +
          algebraMap E K (-c₂) * γ ^ 2 +
          algebraMap E K (-((u ^ Nat.card F + δ₁ * u) + (v ^ Nat.card F + δ₂ * v))) * γ ^ l₁ +
          algebraMap E K (-(c₁ + c₁')) * γ ^ (l₁ + 1) +
          algebraMap E K (-c₀) * γ ^ (2 * l₁) = 0 := by
        simp only [map_neg, map_add, neg_mul, ← IsScalarTower.algebraMap_apply, two_mul]
        simp only [augSidonElem_apply, map_add, add_mul] at hsum
        linear_combination -hsum
      have ha0 : algebraMap F E a = 0 :=
        (eq_zero_of_linear_five_powers_same_eq hlin hl₁_ge hl₁_lt h0).1
      rw [Submodule.mem_bot, IsScalarTower.algebraMap_apply F E K a, ha0, map_zero]
    · have h0 : algebraMap E K (algebraMap F E a) + algebraMap E K (-(u + v)) * γ +
          algebraMap E K (-c₂) * γ ^ 2 +
          algebraMap E K (-(u ^ Nat.card F + δ₁ * u)) * γ ^ l₁ +
          algebraMap E K (-(v ^ Nat.card F + δ₂ * v)) * γ ^ l₂ +
          algebraMap E K (-c₁') * γ ^ (l₁ + 1) +
          algebraMap E K (-c₁) * γ ^ (l₂ + 1) +
          algebraMap E K (-c₀) * γ ^ (l₁ + l₂) = 0 := by
        simp only [map_neg, map_add, neg_mul, ← IsScalarTower.algebraMap_apply]
        simp only [augSidonElem_apply, map_add, add_mul] at hsum
        linear_combination -hsum
      have ha0 : algebraMap F E a = 0 :=
        (eq_zero_of_linear_six_powers_eq hlin hl₁_ge hl₂_ge hl_eq
          (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0).1
      rw [Submodule.mem_bot, IsScalarTower.algebraMap_apply F E K a, ha0, map_zero]
  · rw [eq_bot_iff]
    rintro z ⟨hy, hw⟩
    rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hzy⟩
    rcases mem_augSidonCore_mul_augSidonCore E γ δ₁ δ₂ l₁ l₂ hw with ⟨c₂, c₁, c₁', c₀, hzw⟩
    by_cases hl_eq : l₁ = l₂
    · subst hl_eq
      have h0 : algebraMap E K 0 + algebraMap E K (u + v) * γ +
          algebraMap E K (-c₂) * γ ^ 2 +
          algebraMap E K ((u ^ Nat.card F + δ₁ * u) + (v ^ Nat.card F + δ₂ * v)) * γ ^ l₁ +
          algebraMap E K (-(c₁ + c₁')) * γ ^ (l₁ + 1) +
          algebraMap E K (-c₀) * γ ^ (2 * l₁) = 0 := by
        simp only [map_zero, zero_add, map_neg, map_add, neg_mul, two_mul]
        simp only [augSidonElem_apply] at hzy hzw
        simp only [map_add, add_mul] at hzy
        linear_combination hzy.trans hzw
      obtain ⟨_, huv0, _, hUV0, _, _⟩ :=
        eq_zero_of_linear_five_powers_same_eq hlin hl₁_ge hl₁_lt h0
      rw [Submodule.mem_bot, ← hzy]
      simp only [augSidonElem_apply]
      have h1 : algebraMap E K u * γ + algebraMap E K v * γ = 0 := by
        rw [← add_mul, ← map_add, huv0, map_zero, zero_mul]
      have h2 : algebraMap E K (u ^ Nat.card F + δ₁ * u) * γ ^ l₁ +
          algebraMap E K (v ^ Nat.card F + δ₂ * v) * γ ^ l₁ = 0 := by
        rw [← add_mul, ← map_add, hUV0, map_zero, zero_mul]
      linear_combination h1 + h2
    · have h0 : algebraMap E K 0 + algebraMap E K (u + v) * γ +
          algebraMap E K (-c₂) * γ ^ 2 +
          algebraMap E K (u ^ Nat.card F + δ₁ * u) * γ ^ l₁ +
          algebraMap E K (v ^ Nat.card F + δ₂ * v) * γ ^ l₂ +
          algebraMap E K (-c₁') * γ ^ (l₁ + 1) +
          algebraMap E K (-c₁) * γ ^ (l₂ + 1) +
          algebraMap E K (-c₀) * γ ^ (l₁ + l₂) = 0 := by
        simp only [map_zero, zero_add, map_neg, map_add, neg_mul]
        simp only [augSidonElem_apply] at hzy hzw
        simp only [map_add, add_mul] at hzy
        linear_combination hzy.trans hzw
      obtain ⟨_, huv0, _, hU0, hV0, _, _, _⟩ := eq_zero_of_linear_six_powers_eq hlin hl₁_ge hl₂_ge
        hl_eq (hL2 l₁ hl₁ l₂ hl₂) (hL2 l₂ hl₂ l₁ hl₁) (by omega) h0
      rw [Submodule.mem_bot, ← hzy]
      simp only [augSidonElem_apply]
      have h1 : algebraMap E K u * γ + algebraMap E K v * γ = 0 := by
        rw [← add_mul, ← map_add, huv0, map_zero, zero_mul]
      rw [hU0, hV0, map_zero, zero_mul, zero_mul, add_zero, add_zero]
      exact h1

/-- For $(\delta_1, l_1) \neq (\delta_2, l_2)$ with
$l_1 \neq l_2 \to \delta_1 = \delta_2 \to \forall v \neq 0,\, v^q + \delta_1 v \neq 0$ and any
$\alpha \in K^\times$, $\dim_F(U_{\delta_1, l_1} \cap \alpha U_{\delta_2, l_2}) \le 1$. -/
theorem finrank_inf_cyclicShift_augSidonSubspace_le_one [Finite K]
    {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    {δ₁ δ₂ : E} {l₁ l₂ : ℕ} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L)
    (hne : (δ₁, l₁) ≠ (δ₂, l₂))
    (hcol : l₁ ≠ l₂ → δ₁ = δ₂ → ∀ v : E, v ≠ 0 → v ^ Nat.card F + δ₁ * v ≠ 0) :
    ∀ α : Kˣ, Module.finrank F ↥(augSidonSubspace E γ δ₁ l₁ ⊓
      cyclicShift (α : K) (augSidonSubspace E γ δ₂ l₂)) ≤ 1 :=
  lemma3_9 (disjoint_augSidonCore hlin hL1 hL2 hl₁ hl₂ hne hcol)
    (finrank_inf_cyclicShift_augSidonCore_le_one hlin hL1 hL2 hl₁ hl₂ hne)
    (isInternalDirectSum3_baseField_sup_mul hlin hL1 hL2 hl₁ hl₂)

/-- General multi-orbit assembly for any collision-free subset $S \subseteq E \times L$ of
augmented Sidon parameters. -/
theorem theorem3_11_of_subset [Finite K] {E : IntermediateField F K}
    (hk : 2 ≤ Module.finrank F E) {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {L : Finset ℕ} (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂)
    (S : Finset (E × ℕ)) (hSL : ∀ p ∈ S, p.2 ∈ L)
    (hS_col : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 ≠ p₂.2 → p₁.1 = p₂.1 →
      ∀ v : E, v ≠ 0 → v ^ Nat.card F + p₁.1 * v ≠ 0) :
    let C := ⋃ p : {p : E × ℕ // p ∈ S}, cyclicOrbit F K (augSidonSubspace E γ p.1.1 p.1.2)
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode (Module.finrank F E + 1) C ∧
      SubspaceCode.IsMinDistCode (2 * Module.finrank F E) C ∧
      C.ncard = S.card * ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) ∧
      (S.Nonempty → HasMinSubspaceDist (2 * Module.finrank F E) C) := by
  intro C
  have hdim : ∀ p : {p : E × ℕ // p ∈ S},
      Module.finrank F (augSidonSubspace E γ p.1.1 p.1.2) = Module.finrank F E + 1 := fun p ↦ by
    obtain ⟨hl1, hlr⟩ := hL1 p.1.2 (hSL p.1 p.2)
    exact finrank_augSidonSubspace hlin p.1.1 (by omega) (by omega)
  have hsidon : ∀ p : {p : E × ℕ // p ∈ S},
      IsSidonSpace F (augSidonSubspace E γ p.1.1 p.1.2) := fun p ↦ by
    obtain ⟨hl1, hlr⟩ := hL1 p.1.2 (hSL p.1 p.2)
    exact lemma3_10 hlin p.1.1 (by omega) hlr
  have hcross : ∀ p₁ p₂ : {p : E × ℕ // p ∈ S}, p₁ ≠ p₂ → ∀ α : Kˣ,
      Module.finrank F ↥(augSidonSubspace E γ p₁.1.1 p₁.1.2 ⊓
        cyclicShift (α : K) (augSidonSubspace E γ p₂.1.1 p₂.1.2)) ≤ 1 := by
    intro p₁ p₂ hp α
    have hpair : (p₁.1.1, p₁.1.2) ≠ (p₂.1.1, p₂.1.2) := fun h ↦ hp (Subtype.ext (Prod.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h)))
    exact finrank_inf_cyclicShift_augSidonSubspace_le_one hlin hL1 hL2
      (hSL p₁.1 p₁.2) (hSL p₂.1 p₂.2) hpair (hS_col p₁.1 p₁.2 p₂.1 p₂.2) α
  have hk1 : 2 ≤ Module.finrank F E + 1 := by omega
  have hdist_eq : 2 * (Module.finrank F E + 1) - 2 = 2 * Module.finrank F E := by omega
  obtain ⟨hcyc, hconst, hmin, hcard⟩ :=
    multiOrbitCode_card_and_isMinDistCode hk1
      (fun p : {p : E × ℕ // p ∈ S} ↦ augSidonSubspace E γ p.1.1 p.1.2) hdim hsidon hcross
  rw [hdist_eq] at hmin
  have hcard_idx : Nat.card {p : E × ℕ // p ∈ S} = S.card := by
    simp
  rw [hcard_idx] at hcard
  refine ⟨hcyc, hconst, hmin, hcard, fun hS_ne ↦ ?_⟩
  rcases hS_ne with ⟨p₀, hp₀⟩
  let _ : Nonempty {p : E × ℕ // p ∈ S} := ⟨⟨p₀, hp₀⟩⟩
  have hhas := multiOrbitCode_hasMinSubspaceDist hk1
    (fun p : {p : E × ℕ // p ∈ S} ↦ augSidonSubspace E γ p.1.1 p.1.2) hdim hsidon hcross
  rwa [hdist_eq] at hhas

/-- **Theorem 3.11**: for any nonempty valid exponent set $L$ ($l_0 = \min L$),
taking all $q^k$ parameters $\delta \in E$ at $l_0$ together with all
$q^k - \frac{q^k - 1}{q - 1}$ non-colliding parameters $\delta \in \mathrm{AugGoodParam}(F, E)$
at each $l \in L \setminus \{l_0\}$ yields a cyclic constant-dimension-$(k + 1)$ subspace code of
exact minimum subspace distance $2k$ and cardinality
$\bigl(q^k + (|L| - 1)\bigl(q^k - \frac{q^k - 1}{q - 1}\bigr)\bigr)\frac{q^n - 1}{q - 1}$. -/
theorem theorem3_11 [Finite K] {E : IntermediateField F K}
    (hk : 2 ≤ Module.finrank F E) {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (L : Finset ℕ) (hL_ne : L.Nonempty)
    (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂) :
    let l₀ := L.min' hL_ne
    let C := (⋃ δ : E, cyclicOrbit F K (augSidonSubspace E γ δ l₀)) ∪
      (⋃ p : AugGoodParam F E × {l : ℕ // l ∈ L.erase l₀},
        cyclicOrbit F K (augSidonSubspace E γ p.1.1 p.2.1))
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode (Module.finrank F E + 1) C ∧
      HasMinSubspaceDist (2 * Module.finrank F E) C ∧
      C.ncard = (Nat.card F ^ Module.finrank F E +
          (L.card - 1) * (Nat.card F ^ Module.finrank F E -
            (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1))) *
        ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) := by
  let _ : Finite E := Subtype.finite
  have _ : Finite (AugGoodParam F E) := Subtype.finite
  intro l₀ C
  let Idx := E ⊕ (AugGoodParam F E × {l : ℕ // l ∈ L.erase l₀})
  have _ : Finite Idx := by
    dsimp only [Idx]
    infer_instance
  let param : Idx → E × ℕ := Sum.elim (fun δ ↦ (δ, l₀)) (fun p ↦ (p.1.1, p.2.1))
  have hC_eq :
      C = ⋃ idx : Idx, cyclicOrbit F K (augSidonSubspace E γ (param idx).1 (param idx).2) := by
    ext W
    simp [C, Idx, param, Set.mem_union, Set.mem_iUnion]
  have hparam_mem : ∀ idx : Idx, (param idx).2 ∈ L := by
    intro idx
    dsimp only [Idx] at idx
    rcases idx with δ | ⟨_, ⟨l, hl⟩⟩
    · exact Finset.min'_mem L hL_ne
    · exact Finset.mem_of_mem_erase hl
  have hparam_inj : Function.Injective param := by
    intro idx₁ idx₂ h
    dsimp only [Idx] at idx₁ idx₂
    rcases idx₁ with δ₁ | ⟨⟨δ₁, _⟩, ⟨l₁, hl₁⟩⟩ <;>
      rcases idx₂ with δ₂ | ⟨⟨δ₂, _⟩, ⟨l₂, hl₂⟩⟩
    · exact congrArg Sum.inl (Prod.mk.inj h).1
    · exact False.elim ((Finset.ne_of_mem_erase hl₂) (Prod.mk.inj h).2.symm)
    · exact False.elim ((Finset.ne_of_mem_erase hl₁) (Prod.mk.inj h).2)
    · have hp := Prod.mk.inj h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2))
  have hdim : ∀ idx : Idx,
      Module.finrank F (augSidonSubspace E γ (param idx).1 (param idx).2) =
        Module.finrank F E + 1 := fun idx ↦ by
    obtain ⟨hl1, hlr⟩ := hL1 (param idx).2 (hparam_mem idx)
    exact finrank_augSidonSubspace hlin (param idx).1 (by omega) (by omega)
  have hsidon : ∀ idx : Idx,
      IsSidonSpace F (augSidonSubspace E γ (param idx).1 (param idx).2) := fun idx ↦ by
    obtain ⟨hl1, hlr⟩ := hL1 (param idx).2 (hparam_mem idx)
    exact lemma3_10 hlin (param idx).1 (by omega) hlr
  have hcross : ∀ idx₁ idx₂ : Idx, idx₁ ≠ idx₂ → ∀ α : Kˣ,
      Module.finrank F ↥(augSidonSubspace E γ (param idx₁).1 (param idx₁).2 ⊓
        cyclicShift (α : K) (augSidonSubspace E γ (param idx₂).1 (param idx₂).2)) ≤ 1 := by
    intro idx₁ idx₂ hne α
    have hpair : param idx₁ ≠ param idx₂ := fun h ↦ hne (hparam_inj h)
    have hcol : (param idx₁).2 ≠ (param idx₂).2 → (param idx₁).1 = (param idx₂).1 →
        ∀ v : E, v ≠ 0 → v ^ Nat.card F + (param idx₁).1 * v ≠ 0 := by
      intro hne_l heq_δ
      dsimp only [Idx] at idx₁ idx₂
      rcases idx₁ with δ₁ | ⟨⟨δ₁, hδ₁⟩, ⟨l₁, _⟩⟩
      · rcases idx₂ with δ₂ | ⟨⟨δ₂, hδ₂⟩, ⟨l₂, _⟩⟩
        · exact False.elim (hne_l rfl)
        · dsimp only [param, Sum.elim_inl, Sum.elim_inr] at heq_δ ⊢
          rw [heq_δ]
          exact hδ₂
      · exact hδ₁
    exact finrank_inf_cyclicShift_augSidonSubspace_le_one hlin hL1 hL2
      (hparam_mem idx₁) (hparam_mem idx₂) hpair hcol α
  have hk1 : 2 ≤ Module.finrank F E + 1 := by omega
  have hdist_eq : 2 * (Module.finrank F E + 1) - 2 = 2 * Module.finrank F E := by omega
  obtain ⟨hcyc, hconst, _, hcard⟩ :=
    multiOrbitCode_card_and_isMinDistCode hk1
      (fun idx : Idx ↦ augSidonSubspace E γ (param idx).1 (param idx).2) hdim hsidon hcross
  let _ : Nonempty Idx := ⟨Sum.inl 0⟩
  have hhas := multiOrbitCode_hasMinSubspaceDist hk1
    (fun idx : Idx ↦ augSidonSubspace E γ (param idx).1 (param idx).2) hdim hsidon hcross
  rw [hdist_eq] at hhas
  have hcard_idx : Nat.card Idx =
      Nat.card F ^ Module.finrank F E +
        (L.card - 1) * (Nat.card F ^ Module.finrank F E -
          (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1)) := by
    have herase : Nat.card {l : ℕ // l ∈ L.erase l₀} = L.card - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.min'_mem L hL_ne)]
    dsimp only [Idx]
    rw [Nat.card_sum, Nat.card_prod,
      Module.natCard_eq_pow_finrank (K := F) (V := E),
      natCard_augGoodParam F E, herase, mul_comm (Nat.card F ^ Module.finrank F E - _)]
  rw [hcard_idx] at hcard
  rw [hC_eq]
  exact ⟨hcyc, hconst, hhas, hcard⟩

/-- Existence of a finite field tower and cyclic constant-dimension-$(k + 1)$ subspace code
with $|F| = p^m$, $[K : F] = rk$, minimum subspace distance $2k$, and cardinality
$\bigl(q^k + (|L| - 1)\bigl(q^k - \frac{q^k - 1}{q - 1}\bigr)\bigr)\frac{q^{rk} - 1}{q - 1}$
for any nonempty valid exponent set $L$. -/
theorem exists_theorem3_11_code (p : ℕ) [Fact p.Prime] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 7 ≤ r)
    (L : Finset ℕ) (hL_ne : L.Nonempty)
    (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < r)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod p) K)
      (F : IntermediateField (ZMod p) K) (C : Set (Submodule F K)),
      Nat.card F = p ^ m ∧
      Module.finrank F K = r * k ∧
      IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode (k + 1) C ∧
      HasMinSubspaceDist (2 * k) C ∧
      C.ncard = (Nat.card F ^ k +
          (L.card - 1) * (Nat.card F ^ k -
            (Nat.card F ^ k - 1) / (Nat.card F - 1))) *
        ((Nat.card F ^ (r * k) - 1) / (Nat.card F - 1)) := by
  obtain ⟨K, instField, instFin, instAlg, F, E, hcardF, hfinE, hfinEK, hfinFK,
    γ, poly, hpoly_irr, hpoly_deg, hpoly_eval⟩ :=
    exists_fieldTower_and_irreducible_root p (m := m) (k := k) (r := r) hm (by omega) (by omega)
  have _ : Finite F := Subtype.finite
  have hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)) :=
    linearIndependent_powers_of_root_irreducible hfinEK ⟨poly, hpoly_irr, hpoly_deg, hpoly_eval⟩
  have hlin' : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)) := by
    subst hfinEK
    exact hlin
  have hL1' : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K := by
    rw [hfinEK]
    exact hL1
  obtain ⟨hcyc, hconst, hhas, hcard⟩ :=
    theorem3_11 (hfinE ▸ hk) hlin' L hL_ne hL1' hL2
  rw [hfinE] at hconst hhas hcard
  rw [hfinFK] at hcard
  let l₀ := L.min' hL_ne
  exact ⟨K, instField, instFin, instAlg, F,
    (⋃ δ : E, cyclicOrbit F K (augSidonSubspace E γ δ l₀)) ∪
      (⋃ q : AugGoodParam F E × {l : ℕ // l ∈ L.erase l₀},
        cyclicOrbit F K (augSidonSubspace E γ q.1.1 q.2.1)),
    hcardF, hfinFK, hcyc, hconst, hhas, hcard⟩

/-- Lower bound on the extremal constant-dimension code size $A_q(n, k + 1, 2k)$ from the
multi-exponent augmented Sidon construction. -/
theorem theorem3_11_le_maxCodeCard [Finite K] {E : IntermediateField F K}
    (hk : 2 ≤ Module.finrank F E) {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (L : Finset ℕ) (hL_ne : L.Nonempty)
    (hL1 : ∀ l ∈ L, 3 ≤ l ∧ 2 * l < Module.finrank E K)
    (hL2 : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ + 1 ≠ l₂) :
    (Nat.card F ^ Module.finrank F E +
        (L.card - 1) * (Nat.card F ^ Module.finrank F E -
          (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1))) *
      ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) ≤
      SubspaceCode.maxCodeCard F K (Module.finrank F E + 1) (2 * Module.finrank F E) := by
  obtain ⟨_, hconst, hhas, hcard⟩ := theorem3_11 hk hlin L hL_ne hL1 hL2
  exact hcard ▸ hconst.ncard_le_maxCodeCard hhas.1

/-- Concrete parameter comparison for $p = 2, m = 4$ ($q = 2^4$), $k = 14$, contrasting the
$r = 5$ ($n = 70$) empty-range arithmetic with the realizable $r = 7$ (`oddAugExpSet 7 = {3}`)
and multi-exponent $r = 11$ (`oddAugExpSet 11 = {3, 5}`) instances. -/
theorem example3_12 :
    (oddAugExpSet 7).card = 1 ∧
      (oddAugExpSet 11).card = 2 ∧
      (oddAugExpSet 5).card = 0 ∧
      (quarterOddAugExpSet 5).card = 0 ∧
      2 ^ 280 - 1 < 1 * 2 ^ 56 * (2 ^ 280 - 1) / (2 ^ 4 - 1) ∧
      (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
        (F : IntermediateField (ZMod 2) K) (C : Set (Submodule F K)),
        Nat.card F = 2 ^ 4 ∧
        Module.finrank F K = 7 * 14 ∧
        IsCyclicSubspaceCode F K C ∧
        SubspaceCode.IsConstantDimCode 15 C ∧
        HasMinSubspaceDist 28 C ∧
        C.ncard = (2 ^ 4) ^ 14 * (((2 ^ 4) ^ (7 * 14) - 1) / (2 ^ 4 - 1)) ∧
        (2 ^ 4) ^ (7 * 14) - 1 < C.ncard) ∧
      (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
        (F : IntermediateField (ZMod 2) K) (C : Set (Submodule F K)),
        Nat.card F = 2 ^ 4 ∧
        Module.finrank F K = 11 * 14 ∧
        IsCyclicSubspaceCode F K C ∧
        SubspaceCode.IsConstantDimCode 15 C ∧
        HasMinSubspaceDist 28 C ∧
        (2 ^ 4) ^ 14 * (((2 ^ 4) ^ (11 * 14) - 1) / (2 ^ 4 - 1)) < C.ncard) := by
  have hcard7 : (oddAugExpSet 7).card = 1 := by decide
  have hcard11 : (oddAugExpSet 11).card = 2 := by decide
  have hcard5 : (oddAugExpSet 5).card = 0 := by decide
  have hqcard5 : (quarterOddAugExpSet 5).card = 0 := by decide
  have hcmp5 : 2 ^ 280 - 1 < 1 * 2 ^ 56 * (2 ^ 280 - 1) / (2 ^ 4 - 1) := by omega
  obtain ⟨K₇, instF₇, instFin₇, instAlg₇, F₇, C₇, hq₇, hn₇, hcyc₇, hconst₇, hhas₇, hcardC₇⟩ :=
    exists_theorem3_11_code 2 (m := 4) (k := 14) (r := 7) (by omega) (by omega) (by omega)
      (oddAugExpSet 7) (oddAugExpSet_nonempty (by omega))
      (fun _ hl ↦ mem_oddAugExpSet_bounds hl)
      (fun _ hl₁ _ hl₂ ↦ oddAugExpSet_add_one_ne hl₁ hl₂)
  rw [hq₇, hcard7] at hcardC₇
  simp only [Nat.sub_self, zero_mul, add_zero] at hcardC₇
  obtain ⟨K₁₁, instF₁₁, instFin₁₁, instAlg₁₁, F₁₁, C₁₁,
    hq₁₁, hn₁₁, hcyc₁₁, hconst₁₁, hhas₁₁, hcardC₁₁⟩ :=
    exists_theorem3_11_code 2 (m := 4) (k := 14) (r := 11) (by omega) (by omega) (by omega)
      (oddAugExpSet 11) (oddAugExpSet_nonempty (by omega))
      (fun _ hl ↦ mem_oddAugExpSet_bounds hl)
      (fun _ hl₁ _ hl₂ ↦ oddAugExpSet_add_one_ne hl₁ hl₂)
  rw [hq₁₁, hcard11] at hcardC₁₁
  refine ⟨hcard7, hcard11, hcard5, hqcard5, hcmp5,
    ⟨K₇, instF₇, instFin₇, instAlg₇, F₇, C₇, hq₇, hn₇, hcyc₇, hconst₇, hhas₇, hcardC₇, ?_⟩,
    ⟨K₁₁, instF₁₁, instFin₁₁, instAlg₁₁, F₁₁, C₁₁, hq₁₁, hn₁₁, hcyc₁₁, hconst₁₁, hhas₁₁, ?_⟩⟩
  · rw [hcardC₇]
    omega
  · rw [hcardC₁₁, Nat.add_mul]
    exact Nat.lt_add_of_pos_right
      (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.div_pos (by decide) (by decide)))

end MultiOrbitConstruction

end Papers.arxiv_2305_13913

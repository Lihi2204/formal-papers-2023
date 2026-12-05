module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.MuAndKobayashi

/-!
# Clipped Morphism Symmetries, Decidable Period Checks, and Small-Period Cubefreeness

This module provides shared foundations for clipped Thue–Morse morphisms and Section 2.2–2.3
power-freeness proofs of Shallit, Shur, and Zorcic, *Power-free complementary binary morphisms*
(`arXiv:2310.15064`), inside `namespace Papers.arxiv_2310_15064` under standard Lean axioms:

1. `HasClippedCubefreeShape` (the prefix/suffix shape condition of Lemma `l:cubefree`) and its
   closure under reversal and bitwise complementation.
2. Morphism symmetry transfers (`reverse`, `thetaMorph`), uniform-block synchronization
   (`dvd_period_reduction_sync`), and slice/expansion indexing helpers.
3. Executable Boolean checkers (`hasBoundedPeriodBool`, `hasCubeRangeBool`, `wordsOfLen`,
   `isOverlapFreeBool`) and elimination of small-period cubes (`1 ≤ |X| ≤ 4`) under Shape A
   (`not_cube_le_four_clipFactorMorph_shape_a`).
-/

public section

namespace Papers.arxiv_2310_15064

/-! ### 1. Clipped Cubefree Shape and Overlap-Free Factor Closure -/

section ClippedShape

/-- Shape condition from Lemma `l:cubefree`: `v` either begins with `0110`/`1001` and ends with
`0010`/`1101`, or begins with `0100`/`1011` and ends with `0110`/`1001`. -/
@[expose] def HasClippedCubefreeShape (v : List Bool) : Prop :=
  (([false, true, true, false] <+: v ∨ [true, false, false, true] <+: v) ∧
      ([false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)) ∨
    (([false, true, false, false] <+: v ∨ [true, false, true, true] <+: v) ∧
      ([false, true, true, false] <:+ v ∨ [true, false, false, true] <:+ v))

lemma hasClippedCubefreeShape_def (v : List Bool) :
    HasClippedCubefreeShape v =
      ((([false, true, true, false] <+: v ∨ [true, false, false, true] <+: v) ∧
          ([false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)) ∨
        (([false, true, false, false] <+: v ∨ [true, false, true, true] <+: v) ∧
          ([false, true, true, false] <:+ v ∨ [true, false, false, true] <:+ v))) := rfl

@[simp] lemma hasClippedCubefreeShape_iff {v : List Bool} :
    HasClippedCubefreeShape v ↔
      ((([false, true, true, false] <+: v ∨ [true, false, false, true] <+: v) ∧
          ([false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)) ∨
        (([false, true, false, false] <+: v ∨ [true, false, true, true] <+: v) ∧
          ([false, true, true, false] <:+ v ∨ [true, false, false, true] <:+ v))) := Iff.rfl

/-- Words with disjoint 4-letter prefix and suffix have length at least `5`. -/
lemma five_le_length_of_disjoint_four {v p s : List Bool}
    (hp : p <+: v) (hs : s <:+ v) (hp_len : p.length = 4) (hs_len : s.length = 4)
    (hne : p ≠ s) : 5 ≤ v.length := by
  have h4 : 4 ≤ v.length := hp_len ▸ hp.length_le
  by_contra hlt
  have hv4 : v.length = 4 := by omega
  exact hne ((hp.eq_of_length (by omega)).trans (hs.eq_of_length (by omega)).symm)

/-- Any word satisfying `HasClippedCubefreeShape` has length at least `5`. -/
lemma HasClippedCubefreeShape.five_le_length {v : List Bool}
    (hv : HasClippedCubefreeShape v) : 5 ≤ v.length := by
  rw [hasClippedCubefreeShape_iff] at hv
  rcases hv with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> rcases hp with hp | hp <;> rcases hs with hs | hs <;>
    exact five_le_length_of_disjoint_four hp hs (by decide) (by decide) (by decide)

/-- `HasClippedCubefreeShape` is preserved under reversal. -/
lemma HasClippedCubefreeShape.reverse {v : List Bool} (hv : HasClippedCubefreeShape v) :
    HasClippedCubefreeShape v.reverse := by
  rw [hasClippedCubefreeShape_iff] at hv ⊢
  rcases hv with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> [refine Or.inr ⟨?_, ?_⟩; refine Or.inl ⟨?_, ?_⟩] <;>
    first
    | exact hs.elim (fun h ↦ Or.inl (by simpa using List.reverse_prefix.mpr h))
        (fun h ↦ Or.inr (by simpa using List.reverse_prefix.mpr h))
    | exact hp.elim (fun h ↦ Or.inl (by simpa using List.reverse_suffix.mpr h))
        (fun h ↦ Or.inr (by simpa using List.reverse_suffix.mpr h))

/-- `HasClippedCubefreeShape` is preserved under bitwise complement. -/
lemma HasClippedCubefreeShape.bitCompl {v : List Bool} (hv : HasClippedCubefreeShape v) :
    HasClippedCubefreeShape v.bitCompl := by
  rw [hasClippedCubefreeShape_iff] at hv ⊢
  simp only [List.bitCompl_def]
  rcases hv with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> [left; right] <;>
    exact ⟨hp.elim (fun h ↦ Or.inr (by simpa using h.map (!·)))
      (fun h ↦ Or.inl (by simpa using h.map (!·))), hs.elim
      (fun h ↦ Or.inr (by simpa using h.map (!·))) (fun h ↦ Or.inl (by simpa using h.map (!·)))⟩

/-- Every finite factor of `TauCeti.thueMorse` is overlap-free. -/
lemma isOverlapFreeWord_of_isFactorOfInf_thueMorse {v : List Bool}
    (hv : List.IsFactorOfInf v TauCeti.thueMorse) : List.IsOverlapFreeWord v :=
  List.isOverlapFreeWord_iff.mpr fun _ hu ↦
    List.isOverlapFreeInf_iff.mp List.isOverlapFreeInf_thueMorse _
      (List.IsFactorOfInf.of_infix hu hv)

/-- Bitwise complement preserves overlap-freeness. -/
lemma isOverlapFreeWord_bitCompl {w : List Bool} (hw : List.IsOverlapFreeWord w) :
    List.IsOverlapFreeWord w.bitCompl :=
  isExtPowerFreeWord_two_plus_iff.mp
    (isExtPowerFreeWord_bitCompl_iff.mpr (isExtPowerFreeWord_two_plus_iff.mpr hw))

/-- Reversal preserves overlap-freeness. -/
lemma isOverlapFreeWord_reverse {w : List Bool} (hw : List.IsOverlapFreeWord w) :
    List.IsOverlapFreeWord w.reverse :=
  isExtPowerFreeWord_two_plus_iff.mp
    (isExtPowerFreeWord_reverse_iff.mpr (isExtPowerFreeWord_two_plus_iff.mpr hw))

end ClippedShape

/-! ### 2. Morphism Symmetries, Block Indexing, and Period Reduction -/

section MorphismHelpers

/-- Power-freeness is preserved under morphism reversal. -/
lemma isExtPowerFreeMorphism_reverse_iff {β : Type*} {α : ExtReal}
    {h : WordMorphism β} : IsExtPowerFreeMorphism α h.reverse ↔ IsExtPowerFreeMorphism α h := by
  simp only [isExtPowerFreeMorphism_iff]
  refine ⟨fun hrev w hw ↦ ?_, fun hh w hw ↦ ?_⟩
  · have hex := hrev w.reverse (isExtPowerFreeWord_reverse_iff.mpr hw)
    rwa [WordMorphism.expand_reverse, isExtPowerFreeWord_reverse_iff] at hex
  · have hex := hh w.reverse (isExtPowerFreeWord_reverse_iff.mpr hw)
    rwa [← isExtPowerFreeWord_reverse_iff, ← WordMorphism.expand_reverse,
      List.reverse_reverse] at hex

/-- Power-freeness is preserved under precomposition with `thetaMorph`. -/
lemma isExtPowerFreeMorphism_comp_thetaMorph_iff {α : ExtReal} {h : WordMorphism Bool} :
    IsExtPowerFreeMorphism α (h.comp thetaMorph) ↔ IsExtPowerFreeMorphism α h := by
  simp only [isExtPowerFreeMorphism_iff, WordMorphism.expand_comp, expand_thetaMorph]
  refine ⟨fun hc w hw ↦ ?_, fun hh w hw ↦ ?_⟩
  · simpa [List.bitCompl_bitCompl] using
      hc w.bitCompl (isExtPowerFreeWord_bitCompl_iff.mpr hw)
  · exact hh w.bitCompl (isExtPowerFreeWord_bitCompl_iff.mpr hw)

/-- Reversing `v` reverses `clipFactorMorph v`. -/
lemma clipFactorMorph_reverse (v : List Bool) :
    clipFactorMorph v.reverse = (clipFactorMorph v).reverse := by
  apply WordMorphism.ext; funext b
  cases b <;> simp [WordMorphism.reverse_mapLetter, List.bitCompl_def, List.map_reverse]

/-- Complementing `v` precomposes `clipFactorMorph v` with `thetaMorph`. -/
lemma clipFactorMorph_bitCompl (v : List Bool) :
    clipFactorMorph v.bitCompl = (clipFactorMorph v).comp thetaMorph := by
  apply WordMorphism.ext; funext b
  cases b <;> simp [WordMorphism.comp_mapLetter, List.bitCompl_bitCompl]

/-- Composition of complementary binary morphisms is complementary. -/
lemma isComplementary_comp {g h : WordMorphism Bool}
    (hg : IsComplementary g) (hh : IsComplementary h) : IsComplementary (g.comp h) := by
  rw [isComplementary_iff] at hg hh ⊢
  rw [WordMorphism.comp_mapLetter, WordMorphism.comp_mapLetter, hh]
  induction h.mapLetter false with
  | nil => simp [WordMorphism.expand_nil, List.bitCompl_nil]
  | cons a u ih =>
    rw [List.bitCompl_cons, WordMorphism.expand_cons, WordMorphism.expand_cons, ih]
    have ha : g.mapLetter (!a) = (g.mapLetter a).bitCompl := by
      cases a <;> simp [hg, List.bitCompl_bitCompl]
    simp [ha, List.bitCompl_def]

/-- Composition of uniform morphisms multiplies their lengths. -/
lemma isUniformMorphism_comp {β : Type*} {k₁ k₂ : ℕ} {g h : WordMorphism β}
    (hg : IsUniformMorphism k₁ g) (hh : IsUniformMorphism k₂ h) :
    IsUniformMorphism (k₁ * k₂) (g.comp h) := fun a ↦ by
  rw [WordMorphism.comp_mapLetter, hg.length_expand, hh a]

/-- An overlap-free word with bounded period `p` has length at most `2 * p`. -/
lemma not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree {A : List Bool} {p : ℕ}
    (hA : List.IsOverlapFreeWord A) (hp : List.HasBoundedPeriod A p) : A.length ≤ 2 * p := by
  have h2 := isExtPowerFreeWord_two_plus_iff.mpr hA
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at h2
  by_contra hlt; apply h2 A (List.infix_refl A) p hp
  rw [lt_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ))]
  exact_mod_cast (by omega : 2 * p < A.length)

/-- Any slice `(w.drop a).take len` is an infix of `w`. -/
lemma drop_take_infix {β : Type*} (w : List β) (a len : ℕ) : (w.drop a).take len <:+: w :=
  ((List.take_prefix len (w.drop a)).isInfix).trans (List.drop_suffix a w).isInfix

/-- Relating a slice of an infix `U` to the corresponding slice of `W = pref ++ U ++ suff`. -/
lemma drop_take_infix_eq {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) {j len : ℕ} (hj : j + len ≤ U.length) :
    (U.drop j).take len = (W.drop (pref.length + j)).take len := by
  rw [← hfull, List.append_assoc, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Indexing into the expansion of a `k`-uniform morphism at `i = q * k + r`. -/
lemma getElem_expand_of_isUniform {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) (w : List β) (i q r : ℕ)
    (hi : i < (h.expand w).length) (hq : q < w.length) (hr : r < k) (hi_eq : i = q * k + r) :
    (h.expand w)[i]'hi = (h.mapLetter (w[q]'hq))[r]'(by rw [hunif]; exact hr) := by
  simp only [hi_eq, WordMorphism.expand_def]
  exact List.getElem_subst_of_isUniformSubst hunif w hq hr

/-- Length relation for a decomposition `pref ++ U ++ suff = h.expand w` when `h` is `k`-uniform.
-/
lemma length_append_expand_of_isUniform {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) {w pref U suff : List β}
    (hfull : pref ++ U ++ suff = h.expand w) :
    pref.length + U.length + suff.length = w.length * k := by
  have h1 := congrArg List.length hfull
  simpa only [List.length_append, hunif.length_expand, Nat.mul_comm k w.length] using h1

/-- Block-index arithmetic bounds for covering `[x₀, x₁)` by `k`-blocks. -/
lemma block_cover_bounds {k x₀ x₁ W : ℕ} (hk : 1 ≤ k) (hx01 : x₀ < x₁)
    (hx1W : x₁ ≤ W * k) :
    let a₀ := x₀ / k; let b₁ := (x₁ + k - 1) / k
    a₀ * k ≤ x₀ ∧ x₀ < (a₀ + 1) * k ∧ x₁ ≤ b₁ * k ∧ 1 ≤ b₁ ∧
      (b₁ - 1) * k < x₁ ∧ b₁ ≤ W ∧ a₀ < b₁ := by
  intro a₀ b₁
  have ha0_mul : a₀ * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hx0 : x₀ < (a₀ + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hk (a := x₀)
  have hx1 : x₁ ≤ b₁ * k := by
    have h1 := Nat.lt_div_mul_add hk (a := x₁ + k - 1)
    change x₁ + k - 1 < b₁ * k + k at h1
    omega
  have hb1_lt : (b₁ - 1) * k < x₁ := by
    have h1 := Nat.div_mul_le_self (x₁ + k - 1) k
    change b₁ * k ≤ x₁ + k - 1 at h1
    rw [Nat.sub_mul, Nat.one_mul]; omega
  have hb1_W : b₁ ≤ W := by
    by_contra hgt
    have h1 := Nat.div_mul_le_self (x₁ + k - 1) k
    change b₁ * k ≤ x₁ + k - 1 at h1
    have h2 := Nat.mul_le_mul_right k (by omega : W + 1 ≤ b₁)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have ha0_b1 : a₀ < b₁ := by
    by_contra hle
    have h2 := Nat.mul_le_mul_right k (by omega : b₁ ≤ a₀)
    omega
  exact ⟨ha0_mul, hx0, hx1, (Nat.le_div_iff_mul_le hk).mpr (by omega), hb1_lt, hb1_W, ha0_b1⟩

/-- Synchronizing reduction for periods `p = c * k` under synchronizing first and last letters. -/
lemma dvd_period_reduction_sync {k : ℕ} (hk : 1 ≤ k) (h : WordMorphism Bool)
    (hunif : IsUniformMorphism k h)
    (hhead : ∀ a b : Bool, (h.mapLetter a)[0]'(by rw [hunif]; exact hk) =
      (h.mapLetter b)[0]'(by rw [hunif]; exact hk) → a = b)
    (hlast : ∀ a b : Bool,
      (h.mapLetter a)[k - 1]'(by rw [hunif]; exact Nat.sub_lt hk Nat.one_pos) =
      (h.mapLetter b)[k - 1]'(by rw [hunif]; exact Nat.sub_lt hk Nat.one_pos) → a = b)
    {w pref U suff : List Bool} (hfull : pref ++ U ++ suff = h.expand w) {c : ℕ} (hc : 1 ≤ c)
    (hp : List.HasBoundedPeriod U (c * k)) (h2p : 2 * (c * k) < U.length) :
    ∃ u : List Bool, u <:+: w ∧ List.HasBoundedPeriod u c ∧ U.length ≤ k * u.length := by
  have hlen := length_append_expand_of_isUniform hunif hfull
  have hW_len : (h.expand w).length = w.length * k := by rw [hunif.length_expand, Nat.mul_comm]
  set x₀ := pref.length; set x₁ := pref.length + U.length
  set a₀ := x₀ / k; set b₁ := (x₁ + k - 1) / k
  obtain ⟨ha0_mul, hx0_lt, hx1_le, _, hb1_lt', hb1_le_w, ha0_b1⟩ :=
    block_cover_bounds hk (by omega : x₀ < x₁) (by omega : x₁ ≤ w.length * k)
  change a₀ * k ≤ x₀ at ha0_mul
  change x₀ < (a₀ + 1) * k at hx0_lt
  change x₁ ≤ b₁ * k at hx1_le
  change (b₁ - 1) * k < x₁ at hb1_lt'
  change b₁ ≤ w.length at hb1_le_w
  change a₀ < b₁ at ha0_b1
  have h2c : 2 * c < b₁ - a₀ := (Nat.mul_lt_mul_right hk).mp (by
    rw [Nat.mul_assoc, Nat.sub_mul]; omega)
  let v := (w.drop a₀).take (b₁ - a₀)
  have hv_len : v.length = b₁ - a₀ := by simp only [v, List.length_take, List.length_drop]; omega
  refine ⟨v, drop_take_infix w a₀ (b₁ - a₀), ?_, by
    rw [hv_len, Nat.mul_comm, Nat.sub_mul]
    have hle_ab : a₀ * k ≤ b₁ * k := Nat.mul_le_mul_right k ha0_b1.le
    omega⟩
  rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hc, by omega, fun j hj ↦ ?_⟩
  have hij_b1 : a₀ + j + c < b₁ := by omega
  simp only [v, List.getElem_take, List.getElem_drop]
  have blk_eq : ∀ {i₁ r₁ i₂ r₂ : ℕ} (hi₁ : i₁ < w.length) (hr₁ : r₁ < k)
      (hi₂ : i₂ < w.length) (hr₂ : r₂ < k) (hlo : x₀ ≤ i₁ * k + r₁)
      (hhi : i₂ * k + r₂ < x₁) (hdiff : i₁ * k + r₁ + c * k = i₂ * k + r₂),
      (h.mapLetter (w[i₁]'hi₁))[r₁]'(by rw [hunif]; exact hr₁) =
        (h.mapLetter (w[i₂]'hi₂))[r₂]'(by rw [hunif]; exact hr₂) := by
    intro i₁ r₁ i₂ r₂ hi₁ hr₁ hi₂ hr₂ hlo hhi hdiff
    have hW1 : i₁ * k + r₁ < (h.expand w).length := by
      have hle := Nat.mul_le_mul_right k hi₁
      rw [Nat.succ_mul] at hle
      rw [hW_len]; omega
    have hW2 : i₂ * k + r₂ < (h.expand w).length := by
      have hle := Nat.mul_le_mul_right k hi₂
      rw [Nat.succ_mul] at hle
      rw [hW_len]; omega
    have heq := hp.getElem_eq_add (i := i₁ * k + r₁ - x₀) (by omega)
    have hin : ∀ {j' i' : ℕ} (hj' : j' < U.length) (hi' : i' < (h.expand w).length)
        (hij : i' = x₀ + j'), U[j']'hj' = (h.expand w)[i']'hi' := by
      intro j' i' hj' hi' hij
      simp only [← hfull, hij, x₀, List.append_assoc,
        List.getElem_append_right (by omega : pref.length ≤ pref.length + j'),
        Nat.add_sub_cancel_left]
      rw [List.getElem_append_left hj']
    rw [hin _ hW1 (by omega), hin _ hW2 (by omega),
      getElem_expand_of_isUniform hunif w _ i₁ r₁ hW1 hi₁ hr₁ rfl,
      getElem_expand_of_isUniform hunif w _ i₂ r₂ hW2 hi₂ hr₂ rfl] at heq
    exact heq
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_add]
    have hm1 : (a₀ + c) * k + k ≤ (b₁ - 1) * k := by
      have hle := Nat.mul_le_mul_right k (show a₀ + c + 1 ≤ b₁ - 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle; exact hle
    have hlo : x₀ ≤ a₀ * k + (k - 1) := by rw [Nat.add_mul, Nat.one_mul] at hx0_lt; omega
    exact hlast _ _ (blk_eq (by omega) (Nat.sub_lt hk Nat.one_pos) (by omega)
      (Nat.sub_lt hk Nat.one_pos) hlo (by omega) (by ring))
  · exact hhead _ _ (blk_eq (by omega) hk (by omega) hk
      (Nat.le_trans hx0_lt.le (Nat.mul_le_mul_right k (by omega)))
      (lt_of_le_of_lt (Nat.mul_le_mul_right k (by omega : a₀ + (j + c) ≤ b₁ - 1)) hb1_lt')
      (by ring))

end MorphismHelpers

/-! ### 3. Decidable Word Checks and Small-Period Elimination under Shape A -/

section BoolChecksAndSmallCubes

/-- Boolean check for `List.HasBoundedPeriod u p`. -/
@[expose] def hasBoundedPeriodBool (u : List Bool) (p : ℕ) : Bool :=
  decide (1 ≤ p) && decide (p ≤ u.length) && (u.take (u.length - p) == u.drop p)

lemma hasBoundedPeriodBool_def (u : List Bool) (p : ℕ) :
    hasBoundedPeriodBool u p =
      (decide (1 ≤ p) && decide (p ≤ u.length) && (u.take (u.length - p) == u.drop p)) := rfl

/-- Converting `List.HasBoundedPeriod` to `hasBoundedPeriodBool = true`. -/
lemma hasBoundedPeriodBool_of {u : List Bool} {p : ℕ} (hp : List.HasBoundedPeriod u p) :
    hasBoundedPeriodBool u p = true := by
  rcases List.hasBoundedPeriod_iff_take_eq_drop.mp hp with ⟨h1, h2, h3⟩
  simp [hasBoundedPeriodBool, h1, h2, h3]

/-- Converting `hasBoundedPeriodBool = true` to `List.HasBoundedPeriod`. -/
lemma hasBoundedPeriod_of_bool {u : List Bool} {p : ℕ}
    (hp : hasBoundedPeriodBool u p = true) : List.HasBoundedPeriod u p := by
  simp only [hasBoundedPeriodBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact List.hasBoundedPeriod_iff_take_eq_drop.mpr ⟨hp.1.1, hp.1.2, hp.2⟩

/-- Any triple `X ++ X ++ X` with `1 ≤ X.length` has bounded period `X.length`. -/
lemma hasBoundedPeriod_cube {β : Type*} {X : List β} (hX : 1 ≤ X.length) :
    List.HasBoundedPeriod (X ++ X ++ X) X.length := by
  rw [List.hasBoundedPeriod_iff_take_eq_drop]; refine ⟨hX, by simp, ?_⟩
  have h2 : (X ++ X).length = 2 * X.length := by simp; omega
  rw [show (X ++ X ++ X).length - X.length = 2 * X.length by simp; omega,
    ← h2, List.take_left, List.append_assoc, List.drop_left]

/-- Boolean check whether `w` contains a cube `X ++ X ++ X` with `1 ≤ |X| ≤ bound`. -/
@[expose] def hasCubeRangeBool (bound : ℕ) (w : List Bool) : Bool :=
  (List.range bound).any fun p' ↦
    let p := p' + 1
    (List.range (w.length + 1 - 3 * p)).any fun i ↦
      hasBoundedPeriodBool ((w.drop i).take (3 * p)) p

lemma hasCubeRangeBool_def (bound : ℕ) (w : List Bool) :
    hasCubeRangeBool bound w =
      ((List.range bound).any fun p' ↦
        let p := p' + 1
        (List.range (w.length + 1 - 3 * p)).any fun i ↦
          hasBoundedPeriodBool ((w.drop i).take (3 * p)) p) := rfl

/-- If `X ++ X ++ X <:+: w` with `1 ≤ |X| ≤ bound`, then `hasCubeRangeBool bound w = true`. -/
lemma hasCubeRangeBool_of_cube {bound : ℕ} {w X : List Bool}
    (hp1 : 1 ≤ X.length) (hpb : X.length ≤ bound) (hinf : X ++ X ++ X <:+: w) :
    hasCubeRangeBool bound w = true := by
  rcases hinf with ⟨pref, suff, hfull⟩; set p := X.length
  have hlen : pref.length + 3 * p + suff.length = w.length := by
    have := congrArg List.length hfull; simp only [List.length_append] at this; omega
  have htake : (w.drop pref.length).take (3 * p) = X ++ X ++ X := by
    rw [← hfull, List.append_assoc, List.drop_left,
      ← show (X ++ X ++ X).length = 3 * p by simp [p]; omega, List.take_left]
  rw [hasCubeRangeBool, List.any_eq_true]; refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [show p - 1 + 1 = p by omega, List.any_eq_true]
  exact ⟨pref.length, List.mem_range.mpr (by omega),
    by rw [htake]; exact hasBoundedPeriodBool_of (hasBoundedPeriod_cube hp1)⟩

/-- If `hasCubeRangeBool (w.length / 3) w = false`, then `w` is cubefree. -/
lemma isCubefreeWord_of_hasCubeRangeBool_false {w : List Bool}
    (hw : hasCubeRangeBool (w.length / 3) w = false) :
    IsExtPowerFreeWord (ExtReal.ofReal 3) w := by
  rw [isExtPowerFreeWord_three_iff]; intro X hX hinf
  have hlen : X.length * 3 ≤ w.length := by
    have := hinf.length_le; simp only [List.length_append] at this; omega
  have hpb : X.length ≤ w.length / 3 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr hlen
  have h1 := hasCubeRangeBool_of_cube (bound := w.length / 3)
    (List.length_pos_of_ne_nil hX) hpb hinf
  rw [hw] at h1; exact Bool.false_ne_true h1

/-- If `hasCubeRangeBool bound w = true`, then `w` is not cubefree. -/
lemma not_isCubefreeWord_of_hasCubeRangeBool_true {bound : ℕ} {w : List Bool}
    (hw : hasCubeRangeBool bound w = true) : ¬ IsExtPowerFreeWord (ExtReal.ofReal 3) w := by
  rw [hasCubeRangeBool, List.any_eq_true] at hw; rcases hw with ⟨p', _, hi⟩
  rw [List.any_eq_true] at hi; rcases hi with ⟨i, hi, hper_b⟩
  set p := p' + 1; have hip : i + 3 * p ≤ w.length := by rw [List.mem_range] at hi; omega
  have hlen : ((w.drop i).take (3 * p)).length = 3 * p := by simp [List.length_take]; omega
  intro hfree
  rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hfree
  apply hfree _ (drop_take_infix w i (3 * p)) p (hasBoundedPeriod_of_bool hper_b)
  rw [hlen, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))]

/-- Enumerates all binary words of length `n`. -/
@[expose] def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => let rest := wordsOfLen n; rest.map (false :: ·) ++ rest.map (true :: ·)

lemma wordsOfLen_zero : wordsOfLen 0 = [[]] := rfl

lemma wordsOfLen_succ (n : ℕ) :
    wordsOfLen (n + 1) =
      (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·) := rfl

/-- Completeness of `wordsOfLen n`. -/
lemma mem_wordsOfLen : ∀ (n : ℕ) (w : List Bool), w.length = n → w ∈ wordsOfLen n
  | 0, [], _ => by simp [wordsOfLen]
  | n + 1, b :: ws, hw => by
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    have hws := mem_wordsOfLen n ws (by simp only [List.length_cons] at hw; omega)
    cases b <;> [left; right] <;> exact ⟨ws, hws, rfl⟩

/-- Boolean check for `List.IsOverlapFreeWord w`. -/
@[expose] def isOverlapFreeBool (w : List Bool) : Bool :=
  (List.range ((w.length + 1) / 2)).all fun p' ↦
    let p := p' + 1
    (List.range (w.length + 1 - (2 * p + 1))).all fun i ↦
      !(hasBoundedPeriodBool ((w.drop i).take (2 * p + 1)) p)

lemma isOverlapFreeBool_def (w : List Bool) :
    isOverlapFreeBool w =
      ((List.range ((w.length + 1) / 2)).all fun p' ↦
        let p := p' + 1
        (List.range (w.length + 1 - (2 * p + 1))).all fun i ↦
          !(hasBoundedPeriodBool ((w.drop i).take (2 * p + 1)) p)) := rfl

/-- Converting `List.IsOverlapFreeWord w` to `isOverlapFreeBool w = true`. -/
lemma isOverlapFreeBool_of {w : List Bool} (hw : List.IsOverlapFreeWord w) :
    isOverlapFreeBool w = true := by
  rw [isOverlapFreeBool, List.all_eq_true]; intro p' _; rw [List.all_eq_true]; intro i hi
  simp only [Bool.not_eq_true']; by_contra htrue
  have hper := hasBoundedPeriod_of_bool (by simpa using htrue)
  set p := p' + 1; have hip : i + (2 * p + 1) ≤ w.length := by rw [List.mem_range] at hi; omega
  have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree
    (hw.of_infix (drop_take_infix w i (2 * p + 1))) hper
  have hlen : ((w.drop i).take (2 * p + 1)).length = 2 * p + 1 := by simp; omega
  omega

private lemma small_ovf_shape_a_classify {v : List Bool} (hv_ovf : List.IsOverlapFreeWord v)
    (hv_len : v.length ≤ 10) (hp : [false, true, true, false] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v) :
    v = [false, true, true, false, true] ∨
      v = [false, true, true, false, false, true, false] ∨
      v = [false, true, true, false, true, false, false, true, false] ∨
      v = [false, true, true, false, false, true, true, false, true] := by
  have hdec : ((List.range 7).flatMap wordsOfLen).all (fun r ↦
      let u := [false, true, true, false] ++ r
      !(decide ([false, false, true, false] <:+ u) ||
        decide ([true, true, false, true] <:+ u)) || !(isOverlapFreeBool u) ||
        decide (u = [false, true, true, false, true] ∨
          u = [false, true, true, false, false, true, false] ∨
          u = [false, true, true, false, true, false, false, true, false] ∨
          u = [false, true, true, false, false, true, true, false, true])) = true := by
    decide
  rcases hp with ⟨r, rfl⟩
  have hrlen : r.length ≤ 6 := by simp only [List.length_append, List.length_cons] at hv_len; omega
  have h1 := List.all_eq_true.mp hdec r
    (List.mem_flatMap.mpr ⟨r.length, List.mem_range.mpr (by omega), mem_wordsOfLen _ r rfl⟩)
  have hs_dec : (decide ([false, false, true, false] <:+ [false, true, true, false] ++ r) ||
      decide ([true, true, false, true] <:+ [false, true, true, false] ++ r)) = true := by
    rcases hs with hs | hs <;> simp only [hs, decide_true, Bool.true_or, Bool.or_true]
  simp only [hs_dec, isOverlapFreeBool_of hv_ovf, Bool.not_true, Bool.false_or] at h1
  exact of_decide_eq_true h1

private lemma small_ovf_shape_a_no_cube_le_four {v : List Bool}
    (hv : v = [false, true, true, false, true] ∨
      v = [false, true, true, false, false, true, false] ∨
      v = [false, true, true, false, true, false, false, true, false] ∨
      v = [false, true, true, false, false, true, true, false, true])
    {x X : List Bool} (hx : x.length ≤ 4) (hp1 : 1 ≤ X.length) (hp4 : X.length ≤ 4)
    (hinf : X ++ X ++ X <:+: (clipFactorMorph v).expand x) : False := by
  have hdec : [[false, true, true, false, true],
      [false, true, true, false, false, true, false],
      [false, true, true, false, true, false, false, true, false],
      [false, true, true, false, false, true, true, false, true]].all (fun u ↦
      (wordsOfLen 4).all fun w ↦ !(hasCubeRangeBool 4 ((clipFactorMorph u).expand w))) = true := by
    decide
  have hvmem : v ∈ [[false, true, true, false, true],
      [false, true, true, false, false, true, false],
      [false, true, true, false, true, false, false, true, false],
      [false, true, true, false, false, true, true, false, true]] := by
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  let x' := x ++ List.replicate (4 - x.length) false
  have hinf' : X ++ X ++ X <:+: (clipFactorMorph v).expand x' :=
    (WordMorphism.expand_append (clipFactorMorph v) x _).symm ▸ hinf.trans ⟨[], _, rfl⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec v hvmem) x'
    (mem_wordsOfLen 4 x' (by simp [x']; omega))
  rw [hasCubeRangeBool_of_cube hp1 hp4 hinf'] at h1; exact Bool.false_ne_true h1

private lemma shape_a_pair_props {s t : List Bool}
    (hs : s ∈ [[false, false, true, false], [true, true, false, true]])
    (ht : t ∈ [[false, true, true, false], [true, false, false, true]]) :
    s.length = 4 ∧ t.length = 4 ∧ hasCubeRangeBool 4 (s ++ t) = false ∧
      hasBoundedPeriodBool (s ++ t) 3 = false ∧ hasBoundedPeriodBool (s ++ t) 4 = false ∧
      ¬ (s <:+ t.take 3 ++ t.take 3) ∧ ¬ (t <+: s.drop 1 ++ s.drop 1) := by
  have hdec : [[false, false, true, false], [true, true, false, true]].all (fun u ↦
      [[false, true, true, false], [true, false, false, true]].all fun w ↦
        decide (u.length = 4) && decide (w.length = 4) && !(hasCubeRangeBool 4 (u ++ w)) &&
          !(hasBoundedPeriodBool (u ++ w) 3) && !(hasBoundedPeriodBool (u ++ w) 4) &&
          !(decide (u <:+ w.take 3 ++ w.take 3)) &&
          !(decide (w <+: u.drop 1 ++ u.drop 1))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec s hs) t ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2,
    of_decide_eq_false h1.1.2, of_decide_eq_false h1.2⟩

private lemma two_block_no_cube_le_four {A B s t X : List Bool}
    (hA_ovf : List.IsOverlapFreeWord A) (hB_ovf : List.IsOverlapFreeWord B)
    (hs_mem : s ∈ [[false, false, true, false], [true, true, false, true]])
    (ht_mem : t ∈ [[false, true, true, false], [true, false, false, true]])
    (hs : s <:+ A) (ht : t <+: B)
    (hp1 : 1 ≤ X.length) (hp4 : X.length ≤ 4) (hinf : X ++ X ++ X <:+: A ++ B) : False := by
  obtain ⟨hs_len, ht_len, hst_cf, hst_p3, hst_p4, hst_t3, hst_s1⟩ :=
    shape_a_pair_props hs_mem ht_mem
  set p := X.length; have hper := hasBoundedPeriod_cube hp1
  have hnotW : ∀ W, List.IsOverlapFreeWord W → ¬ (X ++ X ++ X <:+: W) := fun W hW h ↦ by
    have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree (hW.of_infix h) hper
    simp only [List.length_append] at hle; omega
  rcases hinf with ⟨pref, suff, hfull⟩
  have hlen : pref.length + 3 * p + suff.length = A.length + B.length := by
    have := congrArg List.length hfull; simp only [List.length_append] at this; omega
  have hpref_lt : pref.length < A.length := by
    by_contra hge; apply hnotW B hB_ovf; refine ⟨pref.drop A.length, suff, ?_⟩
    have hd := congrArg (List.drop A.length) hfull
    rwa [List.drop_left, List.append_assoc, List.drop_append_of_le_length (by omega),
      ← List.append_assoc] at hd
  have hU_gt : A.length < pref.length + 3 * p := by
    by_contra hle; apply hnotW A hA_ovf
    have htk := congrArg (List.take A.length) hfull
    rw [List.take_left, List.take_append, List.take_of_length_le (by
      simp only [List.length_append]; omega)] at htk
    exact ⟨pref, suff.take (A.length - (pref ++ (X ++ X ++ X)).length), htk⟩
  set L := A.drop pref.length; set R := B.take (pref.length + 3 * p - A.length)
  have hL_len : L.length = A.length - pref.length := List.length_drop
  have hR_len : R.length = pref.length + 3 * p - A.length := by
    simp only [R, List.length_take]; omega
  have hLB : (X ++ X ++ X) ++ suff = L ++ B := by
    have hd := congrArg (List.drop pref.length) hfull
    rwa [List.append_assoc, List.drop_left, List.drop_append,
      Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at hd
  have hLR : L ++ R = X ++ X ++ X := by
    have htk := congrArg (List.take (3 * p)) hLB
    have hlen3 : (X ++ X ++ X).length = 3 * p := by simp [p]; omega
    rw [← hlen3, List.take_left, hlen3, List.take_append,
      List.take_of_length_le (by omega), hL_len] at htk
    rw [show 3 * p - (A.length - pref.length) = pref.length + 3 * p - A.length by omega] at htk
    exact htk.symm
  have hL_le : L.length ≤ 2 * p := by
    by_contra hgt
    have hpL := (show L = (X ++ X ++ X).take L.length by rw [← hLR, List.take_left]) ▸
      hper.take (by omega)
    exact absurd (not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree
      (hA_ovf.of_suffix (List.drop_suffix _ _)) hpL) (by omega)
  have hR_le : R.length ≤ 2 * p := by
    by_contra hgt
    have hp_le_R : p ≤ R.length := by rw [hR_len]; omega
    have hR_inf : R <:+: X ++ X ++ X := ⟨L, [], by rw [List.append_nil, hLR]⟩
    have hR_ovf := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree
      (hB_ovf.of_prefix (List.take_prefix _ _)) (hper.infix hR_inf hp_le_R)
    rw [hR_len] at hR_ovf hgt; omega
  have hA4 : 4 ≤ A.length := hs_len ▸ hs.length_le
  have hB4 : 4 ≤ B.length := ht_len ▸ ht.length_le
  have hs_eq : s = A.drop (A.length - 4) := by rcases hs with ⟨l, rfl⟩; simp [hs_len]
  have ht_eq : t = B.take 4 := by rcases ht with ⟨r, rfl⟩; simp [ht_len]
  have h_ge4 : 4 ≤ L.length → 4 ≤ R.length → p = 3 ∨ p = 4 → False := by
    intro hL4 hR4 hp34
    have ha : L.take (L.length - 4) ++ s = L := by
      conv_rhs => rw [← List.take_append_drop (L.length - 4) L]
      congr 1
      rw [hL_len]; simp only [L, List.drop_drop, hs_eq]
      congr 1; omega
    have hb : t ++ R.drop 4 = R := by
      conv_rhs => rw [← List.take_append_drop 4 R]
      congr 1
      simp only [R, ht_eq, List.take_take]
      congr 1; omega
    have hst_len : (s ++ t).length = 8 := by simp [hs_len, ht_len]
    have hper_st := hper.infix ⟨L.take (L.length - 4), R.drop 4, by
      calc L.take (L.length - 4) ++ (s ++ t) ++ R.drop 4
          = (L.take (L.length - 4) ++ s) ++ (t ++ R.drop 4) := by simp only [List.append_assoc]
        _ = L ++ R := by rw [ha, hb]
        _ = X ++ X ++ X := hLR⟩ (by omega)
    rcases hp34 with hp3 | hp4
    · have hp3' : X.length = 3 := hp3
      rw [hp3'] at hper_st
      rw [hasBoundedPeriodBool_of hper_st] at hst_p3; exact Bool.false_ne_true hst_p3.symm
    · have hp4' : X.length = 4 := hp4
      rw [hp4'] at hper_st
      rw [hasBoundedPeriodBool_of hper_st] at hst_p4; exact Bool.false_ne_true hst_p4.symm
  rcases (by omega : p ≤ 2 ∨ p = 3 ∨ p = 4) with hp2 | hp3 | hp4
  · have ha : s.take (4 - L.length) ++ L = s := by
      conv_rhs => rw [← List.take_append_drop (4 - L.length) s]
      congr 1
      rw [hL_len]; simp only [L, hs_eq, List.drop_drop]
      congr 1; omega
    have hb : R ++ t.drop R.length = t := by
      conv_rhs => rw [← List.take_append_drop R.length t]
      congr 1
      rw [ht_eq, List.take_take, Nat.min_eq_left (by omega)]
      conv_lhs => dsimp only [R]; rw [← hR_len]
    have hcube := hasCubeRangeBool_of_cube hp1 hp4 ⟨s.take (4 - L.length), t.drop R.length, by
      calc s.take (4 - L.length) ++ (X ++ X ++ X) ++ t.drop R.length
          = s.take (4 - L.length) ++ (L ++ R) ++ t.drop R.length := by rw [hLR]
        _ = (s.take (4 - L.length) ++ L) ++ (R ++ t.drop R.length) := by
          simp only [List.append_assoc]
        _ = s ++ t := by rw [ha, hb]⟩
    rw [hcube] at hst_cf; exact Bool.false_ne_true hst_cf.symm
  · by_cases hL4 : 4 ≤ L.length
    · by_cases hR4 : 4 ≤ R.length
      · exact h_ge4 hL4 hR4 (Or.inl hp3)
      · have hL6 : L.length = 6 := by omega
        have h2x : (X ++ X).length = 6 := by simp; omega
        have hR_eq : R = X := by
          have h := congrArg (List.drop 6) hLR
          rw [show (6 : ℕ) = L.length from hL6.symm, List.drop_left,
            show L.length = (X ++ X).length from hL6.trans h2x.symm, List.drop_left] at h
          exact h
        have hL_eq : L = X ++ X := by
          have h := congrArg (List.take 6) hLR
          rw [show (6 : ℕ) = L.length from hL6.symm, List.take_left,
            show L.length = (X ++ X).length from hL6.trans h2x.symm, List.take_left] at h
          exact h
        have hX_t : X = t.take 3 := by
          have hR3 : R.length = 3 := by omega
          rw [← hR_eq, ht_eq, List.take_take, Nat.min_eq_left (by omega)]
          dsimp only [R]; rw [← hR_len, hR3]
        have hs_L : s <:+ L := ⟨L.take 2, by
          conv_rhs => rw [← List.take_append_drop 2 L]
          congr 1
          simp only [L, hs_eq, List.drop_drop]
          congr 1; omega⟩
        rw [hL_eq, hX_t] at hs_L; exact hst_t3 hs_L
    · have hL3 : L.length = 3 := by omega
      have hp3' : X.length = 3 := by omega
      have hL_eq : L = X := by
        have h := congrArg (List.take 3) hLR
        rw [show (3 : ℕ) = L.length from hL3.symm, List.take_left, List.append_assoc,
          show L.length = X.length from hL3.trans hp3'.symm, List.take_left] at h
        exact h
      have hR_eq : R = X ++ X := by
        have h := congrArg (List.drop 3) hLR
        rw [show (3 : ℕ) = L.length from hL3.symm, List.drop_left, List.append_assoc,
          show L.length = X.length from hL3.trans hp3'.symm, List.drop_left] at h
        exact h
      have hX_s : X = s.drop 1 := by
        rw [← hL_eq, hs_eq, List.drop_drop, show A.length - 4 + 1 = pref.length by omega]
      have ht_R : t <+: R := ⟨R.drop 4, by
        conv_rhs => rw [← List.take_append_drop 4 R]
        congr 1
        simp only [R, ht_eq, List.take_take]
        congr 1; omega⟩
      rw [hR_eq, hX_s] at ht_R; exact hst_s1 ht_R
  · exact h_ge4 (by omega) (by omega) (Or.inr hp4)

/-- No image under `clipFactorMorph v` of an overlap-free word `v` in Shape A contains a cube
`X ++ X ++ X` with period `1 ≤ |X| ≤ 4`. -/
theorem not_cube_le_four_clipFactorMorph_shape_a {v : List Bool}
    (hv_ovf : List.IsOverlapFreeWord v) (hp : [false, true, true, false] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {w X : List Bool} (hp1 : 1 ≤ X.length) (hp4 : X.length ≤ 4)
    (hinf : X ++ X ++ X <:+: (clipFactorMorph v).expand w) : False := by
  have hk5 : 5 ≤ v.length :=
    hs.elim (fun h ↦ five_le_length_of_disjoint_four hp h (by decide) (by decide) (by decide))
      (fun h ↦ five_le_length_of_disjoint_four hp h (by decide) (by decide) (by decide))
  set k := v.length; have hk1 : 1 ≤ k := by omega
  have hunif := isUniformMorphism_clipFactorMorph v
  rcases hinf with ⟨pref, suff, hfull⟩
  have hlen := length_append_expand_of_isUniform hunif hfull
  set x₀ := pref.length; set x₁ := pref.length + (X ++ X ++ X).length
  set a₀ := x₀ / k; set b₁ := (x₁ + k - 1) / k
  obtain ⟨ha0_mul, hx0_lt, hx1_le, _, _, hb1_le_w, ha0_lt_b1⟩ :=
    block_cover_bounds hk1
      (by dsimp only [x₀, x₁]; simp only [List.length_append]; omega : x₀ < x₁)
      (by change x₁ ≤ w.length * v.length; omega : x₁ ≤ w.length * k)
  change a₀ * k ≤ x₀ at ha0_mul
  change x₀ < (a₀ + 1) * k at hx0_lt
  change x₁ ≤ b₁ * k at hx1_le
  change b₁ ≤ w.length at hb1_le_w
  change a₀ < b₁ at ha0_lt_b1
  rw [Nat.add_mul, Nat.one_mul] at hx0_lt
  let x := (w.drop a₀).take (b₁ - a₀)
  have hx_len : x.length = b₁ - a₀ := by simp only [x, List.length_take, List.length_drop]; omega
  have hUx : X ++ X ++ X <:+: (clipFactorMorph v).expand x := by
    have hwa0 : w.drop a₀ = x ++ w.drop b₁ := by
      conv_lhs => rw [← List.take_append_drop (b₁ - a₀) (w.drop a₀), List.drop_drop,
        show a₀ + (b₁ - a₀) = b₁ by omega]
    have hhex := congrArg (clipFactorMorph v).expand (by
      conv_lhs => rw [← List.take_append_drop a₀ w, hwa0, ← List.append_assoc] :
      w = w.take a₀ ++ x ++ w.drop b₁)
    rw [WordMorphism.expand_append, WordMorphism.expand_append] at hhex
    have hpref_len : ((clipFactorMorph v).expand (w.take a₀)).length = a₀ * k := by
      rw [hunif.length_expand, List.length_take_of_le (by omega), Nat.mul_comm]
    have hx_expand_len : ((clipFactorMorph v).expand x).length = (b₁ - a₀) * k := by
      rw [hunif.length_expand, hx_len, Nat.mul_comm]
    have hsub_le : x₀ - a₀ * k + (X ++ X ++ X).length ≤ (b₁ - a₀) * k := by rw [Nat.sub_mul]; omega
    have h1 : ((clipFactorMorph v).expand x ++ (clipFactorMorph v).expand (w.drop b₁)).drop
        (x₀ - a₀ * k) = (X ++ X ++ X) ++ suff := by
      have hd1 : (pref ++ (X ++ X ++ X) ++ suff).drop (a₀ * k) =
          (clipFactorMorph v).expand x ++ (clipFactorMorph v).expand (w.drop b₁) := by
        rw [hfull.trans hhex, List.append_assoc, ← hpref_len, List.drop_left]
      rw [← hd1, List.append_assoc, List.drop_append_of_le_length ha0_mul, List.append_assoc,
        ← show (pref.drop (a₀ * k)).length = x₀ - a₀ * k from List.length_drop, List.drop_left]
    rw [List.drop_append_of_le_length (by omega)] at h1
    have htake := congrArg (List.take (X ++ X ++ X).length) h1
    rw [List.take_left, List.take_append_of_le_length (by rw [List.length_drop]; omega)] at htake
    exact htake ▸ drop_take_infix _ (x₀ - a₀ * k) _
  have hx_bound : ∀ c : ℕ, 12 + k - 1 + (k - 1) < (c + 1) * k → x.length ≤ c := by
    intro c hc; have hXlen : (X ++ X ++ X).length ≤ 12 := by simp only [List.length_append]; omega
    have hlt_b1 : x₁ + k - 1 < (a₀ + c + 1) * k := by
      have hmul : (a₀ + c + 1) * k = a₀ * k + (c + 1) * k := by ring
      omega
    have hdiv : b₁ ≤ a₀ + c := by
      by_contra hgt; have h1 := Nat.div_mul_le_self (x₁ + k - 1) k
      change b₁ * k ≤ x₁ + k - 1 at h1
      have h2 := Nat.mul_le_mul_right k (by omega : a₀ + c + 1 ≤ b₁); omega
    omega
  by_cases hk10 : k ≤ 10
  · exact small_ovf_shape_a_no_cube_le_four (small_ovf_shape_a_classify hv_ovf hk10 hp hs)
      (hx_bound 4 (by omega)) hp1 hp4 hUx
  · have hx_le_2 : x.length ≤ 2 := hx_bound 2 (by omega)
    have hvc_ovf := isOverlapFreeWord_bitCompl hv_ovf
    rcases x with _ | ⟨a, _ | ⟨b, _ | l⟩⟩
    · simp only [WordMorphism.expand_nil, List.infix_nil, List.append_eq_nil_iff] at hUx
      have hXnil := hUx.1.1; simp only [List.length_eq_zero_iff.mpr hXnil] at hp1; omega
    · simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil] at hUx
      have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree ((by
        cases a <;> [exact hv_ovf; exact hvc_ovf] :
          List.IsOverlapFreeWord ((clipFactorMorph v).mapLetter a)).of_infix hUx)
        (hasBoundedPeriod_cube hp1)
      simp only [List.length_append] at hle; omega
    · simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil] at hUx
      have ha_ovf : List.IsOverlapFreeWord ((clipFactorMorph v).mapLetter a) := by
        cases a <;> [exact hv_ovf; exact hvc_ovf]
      have hb_ovf : List.IsOverlapFreeWord ((clipFactorMorph v).mapLetter b) := by
        cases b <;> [exact hv_ovf; exact hvc_ovf]
      have ha_suf : [false, false, true, false] <:+ (clipFactorMorph v).mapLetter a ∨
          [true, true, false, true] <:+ (clipFactorMorph v).mapLetter a := by
        cases a
        · exact hs
        · exact hs.elim
            (fun h ↦ Or.inr (by simpa [List.bitCompl_def] using h.map (!·)))
            (fun h ↦ Or.inl (by simpa [List.bitCompl_def] using h.map (!·)))
      have hb_pre : [false, true, true, false] <+: (clipFactorMorph v).mapLetter b ∨
          [true, false, false, true] <+: (clipFactorMorph v).mapLetter b := by
        cases b
        · exact Or.inl hp
        · exact Or.inr (by simpa [List.bitCompl_def] using hp.map (!·))
      rcases ha_suf with hs' | hs' <;> rcases hb_pre with ht' | ht' <;>
        exact two_block_no_cube_le_four ha_ovf hb_ovf (by simp) (by simp) hs' ht' hp1 hp4 hUx
    · simp at hx_le_2

end BoolChecksAndSmallCubes

end Papers.arxiv_2310_15064

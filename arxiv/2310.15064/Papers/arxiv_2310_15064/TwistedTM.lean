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

public import Papers.arxiv_2310_15064.BaseCubefree
public import Papers.arxiv_2310_15064.ClippedShape
public import Papers.arxiv_2310_15064.TwistedTMSeqs

/-!
# Twisted Thue–Morse Morphisms (`f_k`, `g_k`) and Second Proof of Theorem `t:3free_lengths`

Formalizes the Section 3.3 Kobayashi–Walnut proof of Theorem `t:3free_lengths` from Shallit,
Shur, and Zorcic, *Power-free complementary binary morphisms* (`arXiv:2310.15064`), inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms, building on `TwistedTMSeqs`,
`ClippedShape` marker localization, and `BaseCubefree`:

1. `thm6a_walnut_check` and `thm6b_walnut_check`: independent verification of Kobayashi's
   conditions `(a)`, `(b1)`, `(b2)`, `(b3)`, and condition `(c)` on
   `{0010, 0100, 0011, 0101, 0110}` for `fSeqMorph k` (`k ≡ 1, 5 (mod 12)`) and `gSeqMorph k`
   (`k ≡ 7, 11 (mod 12)`), proved via `expand_four_cubefree_of_shapeB` (without invoking Section
   2.2's `isCubefree_clipFactorMorph`).
2. `isCubefree_fSeqMorph_mod_twelve` and `isCubefree_gSeqMorph_mod_twelve`: derived via
   `MuAndKobayashi.kobayashi_bool` from `thm6a_walnut_check`, `thm6b_walnut_check`, and
   complement symmetry.
3. `exists_cubefree_uniform_binary_twisted`: second proof of Theorem `t:3free_lengths` via
   `μ^a ∘ ρ^b ∘ f_c` and `μ^a ∘ ρ^b ∘ g_c`.
-/

public section

namespace Papers.arxiv_2310_15064

/-! ### 1. Kobayashi Conditions and `thm6a` / `thm6b` for `f_k` and `g_k` -/

section MorphismCubefreeness

private lemma getElem_clipFactorMorph_mapLetter (v : List Bool) (b : Bool) {r : ℕ}
    (hr : r < ((clipFactorMorph v).mapLetter b).length) :
    ((clipFactorMorph v).mapLetter b)[r] = xor b (v[r]'(by
      cases b <;>
        simpa [clipFactorMorph_false, clipFactorMorph_true, List.bitCompl_def] using hr)) := by
  cases b <;> simp [clipFactorMorph_false, clipFactorMorph_true, List.bitCompl_def]

private lemma clipFactorMorph_expand_bitCompl (v w : List Bool) :
    (clipFactorMorph v).expand w.bitCompl = ((clipFactorMorph v).expand w).bitCompl := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.bitCompl_cons, WordMorphism.expand_cons, WordMorphism.expand_cons, ih]
    have hmap :
        (clipFactorMorph v).mapLetter (!b) = ((clipFactorMorph v).mapLetter b).bitCompl := by
      cases b <;> simp [clipFactorMorph_false, clipFactorMorph_true, List.bitCompl_bitCompl]
    simp [hmap, List.bitCompl_def]

private lemma getElem_infix_eq_twisted {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) {j i : ℕ} (hj : j < U.length) (hi : i < W.length)
    (hij : i = pref.length + j) : U[j]'hj = W[i]'hi := by
  simp only [← hfull, hij, List.append_assoc,
    List.getElem_append_right (by omega : pref.length ≤ pref.length + j), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

private lemma clipFactorMorph_mapLetter_inj_at (v : List Bool) {idx : ℕ} (hidx : idx < v.length)
    {a b : Bool}
    (heq : ((clipFactorMorph v).mapLetter a)[idx]'(by
        rw [isUniformMorphism_clipFactorMorph]; exact hidx) =
      ((clipFactorMorph v).mapLetter b)[idx]'(by
        rw [isUniformMorphism_clipFactorMorph]; exact hidx)) : a = b := by
  rw [getElem_clipFactorMorph_mapLetter, getElem_clipFactorMorph_mapLetter] at heq
  cases a <;> cases b <;> cases hv : v[idx] <;> simp_all

private lemma kobayashi_a_of_overlapFree_pref {z : ℕ → Bool} {k : ℕ} (hk1 : 1 ≤ k)
    (hz_ovf : ∀ w : List Bool, List.IsFactorOfInf w z → List.IsOverlapFreeWord w)
    (hno00 : ¬ (1 ≤ k ∧ ∃ i : ℕ, k = 2 * i ∧ ∀ j < i, z j = z (i + j))) :
    ∀ b : Bool, ∀ p : ℕ,
      List.HasBoundedPeriod ((clipFactorMorph (List.infPrefix z k)).mapLetter b) p →
        k < 2 * p := by
  let h := clipFactorMorph (List.infPrefix z k)
  have hunif : IsUniformMorphism k h :=
    (List.length_infPrefix z k) ▸ isUniformMorphism_clipFactorMorph (List.infPrefix z k)
  intro b p hp
  have hovf_b : List.IsOverlapFreeWord (h.mapLetter b) := by
    have h0 := hz_ovf _ (List.isFactorOfInf_infPrefix z k)
    cases b <;> [exact h0; exact isOverlapFreeWord_bitCompl h0]
  have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree hovf_b hp
  rw [hunif b] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso; apply hno00; refine ⟨hk1, p, heq, fun j hj ↦ ?_⟩
    have hj_len : j + p < (h.mapLetter b).length := by rw [hunif b]; omega
    have hget := hp.getElem_eq_add hj_len
    rw [Nat.add_comm p j]
    cases b
    · simp only [clipFactorMorph_false, List.getElem_infPrefix] at hget; exact hget
    · simp only [clipFactorMorph_true, List.bitCompl_def, List.getElem_map,
        List.getElem_infPrefix] at hget
      exact Bool.not_inj hget

private lemma kobayashi_b1_of_pref {z : ℕ → Bool} {k : ℕ} (hk1 : 1 ≤ k) (hz_zero : z 0 = false) :
    ∀ a b : Bool, a ≠ b →
      ((clipFactorMorph (List.infPrefix z k)).mapLetter a).head? ≠
        ((clipFactorMorph (List.infPrefix z k)).mapLetter b).head? := by
  let h := clipFactorMorph (List.infPrefix z k)
  have hhead : ∀ c : Bool, (h.mapLetter c).head? = some (if c then !(z 0) else z 0) := by
    intro c
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    cases c <;> simp [h, List.infPrefix_def, List.range_succ_eq_map, List.bitCompl_def]
  intro a b hab
  rw [hhead a, hhead b, hz_zero]
  cases a <;> cases b <;> simp_all

private lemma clipFactorMorph_getElem_ne {z : ℕ → Bool} {k idx : ℕ} (hk : idx < k)
    {a b : Bool} (hab : a ≠ b) :
    ((clipFactorMorph (List.infPrefix z k)).mapLetter a)[idx]'(by
      rw [isUniformMorphism_clipFactorMorph, List.length_infPrefix]; exact hk) ≠
    ((clipFactorMorph (List.infPrefix z k)).mapLetter b)[idx]'(by
      rw [isUniformMorphism_clipFactorMorph, List.length_infPrefix]; exact hk) := by
  intro heq
  exact hab (clipFactorMorph_mapLetter_inj_at (List.infPrefix z k)
    (by rw [List.length_infPrefix]; exact hk) heq)

private lemma kobayashi_b2_of_pref {z : ℕ → Bool} {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ a b : Bool, a ≠ b →
      ((clipFactorMorph (List.infPrefix z k)).mapLetter a).getLast? ≠
        ((clipFactorMorph (List.infPrefix z k)).mapLetter b).getLast? := by
  let h := clipFactorMorph (List.infPrefix z k)
  have hunif : IsUniformMorphism k h :=
    (List.length_infPrefix z k) ▸ isUniformMorphism_clipFactorMorph (List.infPrefix z k)
  intro a b hab heq
  have ha_ne : h.mapLetter a ≠ [] := List.ne_nil_of_length_pos (by rw [hunif a]; exact hk1)
  have hb_ne : h.mapLetter b ≠ [] := List.ne_nil_of_length_pos (by rw [hunif b]; exact hk1)
  rw [List.getLast?_eq_some_getLast ha_ne, List.getLast?_eq_some_getLast hb_ne,
    List.getLast_eq_getElem, List.getLast_eq_getElem] at heq
  have hidx : (h.mapLetter a)[k - 1]'(by rw [hunif a]; omega) =
      (h.mapLetter b)[k - 1]'(by rw [hunif b]; omega) := by
    simpa only [hunif a, hunif b] using Option.some.inj heq
  exact clipFactorMorph_getElem_ne (by omega : k - 1 < k) hab hidx

private lemma kobayashi_b3_of_overlapFree_pref {z : ℕ → Bool} {k : ℕ} (hk1 : 1 ≤ k)
    (hno01 : ∀ i : ℕ, ¬ (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, z j = !(z (k - i + j)))) :
    ∀ a b : Bool, ∀ u v v' : List Bool, a ≠ b →
      (clipFactorMorph (List.infPrefix z k)).mapLetter a = u ++ v →
      (clipFactorMorph (List.infPrefix z k)).mapLetter b = v' ++ u →
      k ≤ 2 * u.length → v = v' := by
  let h := clipFactorMorph (List.infPrefix z k)
  have hunif : IsUniformMorphism k h :=
    (List.length_infPrefix z k) ▸ isUniformMorphism_clipFactorMorph (List.infPrefix z k)
  intro a b u v v' hab ha hb h2u
  exfalso
  have hulen : u.length ≤ k := by
    have := congrArg List.length ha; rw [hunif a, List.length_append] at this; omega
  have hul_lt : u.length < k := by
    by_contra hge
    have huk : u.length = k := by omega
    have hvnil : v = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length ha; rw [hunif a, List.length_append, huk] at this; omega)
    have hv'nil : v' = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length hb; rw [hunif b, List.length_append, huk] at this; omega)
    rw [hvnil, List.append_nil] at ha
    rw [hv'nil, List.nil_append] at hb
    have h0 : (h.mapLetter a)[0]'(by rw [hunif a]; exact hk1) =
        (h.mapLetter b)[0]'(by rw [hunif b]; exact hk1) := by
      have := congrArg (·[0]?) (ha.trans hb.symm)
      rw [List.getElem?_eq_getElem (by rw [hunif a]; exact hk1),
        List.getElem?_eq_getElem (by rw [hunif b]; exact hk1)] at this
      exact Option.some.inj this
    exact clipFactorMorph_getElem_ne hk1 hab h0
  refine hno01 u.length ⟨hk1, h2u, hul_lt, fun j hj ↦ ?_⟩
  have hj_k : j < k := by omega
  have hkj_k : k - u.length + j < k := by omega
  have hv'len : v'.length = k - u.length := by
    have := congrArg List.length hb; rw [hunif b, List.length_append] at this; omega
  have ha_len : j < (h.mapLetter a).length := by rw [hunif a]; exact hj_k
  have hvu_len : k - u.length + j < (v' ++ u).length := by rw [← hb, hunif b]; exact hkj_k
  have hb_len : k - u.length + j < (h.mapLetter b).length := by rw [hunif b]; exact hkj_k
  have h1 := congrArg (·[j]?) ha
  rw [List.getElem?_eq_getElem ha_len, List.getElem?_eq_getElem (by rw [← ha]; exact ha_len),
    List.getElem_append_left hj] at h1
  have h2 := congrArg (·[k - u.length + j]?) hb
  rw [List.getElem?_eq_getElem hb_len, List.getElem?_eq_getElem hvu_len,
    List.getElem_append_right (by rw [hv'len]; omega)] at h2
  have hu_eq : u[j]'hj = u[k - u.length + j - v'.length]'(by omega) := by congr 1; omega
  have heq_u : (h.mapLetter a)[j]'ha_len = (h.mapLetter b)[k - u.length + j]'hb_len :=
    (Option.some.inj h1).trans (hu_eq.trans (Option.some.inj h2).symm)
  dsimp only [h] at heq_u
  cases a
  · cases b
    · exact absurd rfl hab
    · simp only [clipFactorMorph_false, clipFactorMorph_true, List.bitCompl_def,
        List.getElem_map, List.getElem_infPrefix] at heq_u
      exact heq_u
  · cases b
    · simp only [clipFactorMorph_true, clipFactorMorph_false, List.bitCompl_def,
        List.getElem_map, List.getElem_infPrefix] at heq_u
      rw [← heq_u, Bool.not_not]
    · exact absurd rfl hab

private lemma isCubefreeWord_walnut_five :
    ∀ w ∈ ([[false, false, true, false], [false, true, false, false],
      [false, false, true, true], [false, true, false, true],
      [false, true, true, false]] : List (List Bool)),
      IsExtPowerFreeWord (ExtReal.ofReal 3) w := by
  intro w hw
  have hdec : ([[false, false, true, false], [false, true, false, false],
      [false, false, true, true], [false, true, false, true],
      [false, true, true, false]] : List (List Bool)).all (fun u ↦
        !(hasCubeRangeBool (u.length / 3) u)) = true := by
    decide
  have h1 := List.all_eq_true.mp hdec w hw
  simp only [Bool.not_eq_true'] at h1
  exact isCubefreeWord_of_hasCubeRangeBool_false h1

private lemma expand_four_cubefree_of_shapeB {z : ℕ → Bool} {k : ℕ} (hk5 : 5 ≤ k)
    (hz_ovf : ∀ u : List Bool, List.IsFactorOfInf u z → List.IsOverlapFreeWord u)
    (hz0 : ¬ ([false, false, true, false, false] <:+: List.infPrefix z k))
    (hz1 : ¬ ([true, true, false, true, true] <:+: List.infPrefix z k))
    (hpreB : [false, true, false, false] <+: List.infPrefix z k)
    (hsufB : [false, true, true, false] <:+ List.infPrefix z k ∨
      [true, false, false, true] <:+ List.infPrefix z k)
    (hno01 : ∀ i : ℕ, ¬ (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, z j = !(z (k - i + j))))
    {w : List Bool} (hw4 : w.length = 4) (hw_cf : IsExtPowerFreeWord (ExtReal.ofReal 3) w) :
    IsExtPowerFreeWord (ExtReal.ofReal 3)
      ((clipFactorMorph (List.infPrefix z k)).expand w) := by
  set v := List.infPrefix z k
  have hv_len : v.length = k := List.length_infPrefix z k
  have hv_ovf : List.IsOverlapFreeWord v := hz_ovf v (List.isFactorOfInf_infPrefix z k)
  have hunif : IsUniformMorphism k (clipFactorMorph v) :=
    hv_len ▸ isUniformMorphism_clipFactorMorph v
  by_contra hnot
  rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hnot
  push Not at hnot
  obtain ⟨U, ⟨pref, suff, hfull⟩, p, hp_per, hle_r⟩ := hnot
  have hp_pos : 0 < p := hp_per.pos
  have h3p : 3 * p ≤ U.length := by
    rw [le_div_iff₀ (by exact_mod_cast hp_pos : (0 : ℝ) < p)] at hle_r
    exact_mod_cast hle_r
  have hlen : pref.length + U.length + suff.length = 4 * k := by
    have h1 := length_append_expand_of_isUniform hunif hfull
    rwa [hw4] at h1
  have hs_vr : [false, false, true, false] <:+ v.reverse := by
    simpa using List.reverse_suffix.mpr hpreB
  have hp_vr : [false, true, true, false] <+: v.reverse ∨
      [true, false, false, true] <+: v.reverse :=
    hsufB.elim (fun h ↦ Or.inl (by simpa using List.reverse_prefix.mpr h))
      (fun h ↦ Or.inr (by simpa using List.reverse_prefix.mpr h))
  by_cases hp4 : p ≤ 4
  · let X := U.take p
    have hX_len : X.length = p := List.length_take_of_le (by omega)
    have htake3p : U.take (3 * p) = X ++ X ++ X := by
      refine List.HasBoundedPeriod.eq_of_take_eq (hp_per.take (by omega : p ≤ 3 * p))
        (hX_len ▸ hasBoundedPeriod_cube (hX_len ▸ hp_pos))
        (by simp [List.length_take, hX_len]; omega) ?_
      rw [List.take_take, Nat.min_eq_left (by omega : p ≤ 3 * p), List.append_assoc]
      conv_rhs => rw [← hX_len, List.take_left]
    have hrevX : X.reverse ++ X.reverse ++ X.reverse <:+:
        (clipFactorMorph v.reverse).expand w.reverse := by
      rw [clipFactorMorph_reverse, WordMorphism.expand_reverse]
      have h := List.reverse_infix.mpr
        ((htake3p ▸ (List.take_prefix (3 * p) U).isInfix).trans ⟨pref, suff, hfull⟩)
      simpa only [List.reverse_append, List.append_assoc] using h
    rcases hp_vr with hp_vr0 | hp_vr1
    · exact not_cube_le_four_clipFactorMorph_shape_a (isOverlapFreeWord_reverse hv_ovf)
        hp_vr0 (Or.inl hs_vr) (by rw [List.length_reverse, hX_len]; exact hp_pos)
        (by rw [List.length_reverse, hX_len]; exact hp4) hrevX
    · have hrevX_bc : X.reverse ++ X.reverse ++ X.reverse <:+:
          (clipFactorMorph v.reverse.bitCompl).expand w.reverse.bitCompl := by
        rwa [clipFactorMorph_bitCompl, WordMorphism.expand_comp, expand_thetaMorph,
          List.bitCompl_bitCompl]
      have hp_vrc : [false, true, true, false] <+: v.reverse.bitCompl := by
        simpa [List.bitCompl_def] using hp_vr1.map (!·)
      have hs_vrc : [true, true, false, true] <:+ v.reverse.bitCompl := by
        simpa [List.bitCompl_def] using hs_vr.map (!·)
      exact not_cube_le_four_clipFactorMorph_shape_a
        (isOverlapFreeWord_bitCompl (isOverlapFreeWord_reverse hv_ovf))
        hp_vrc (Or.inr hs_vrc) (by rw [List.length_reverse, hX_len]; exact hp_pos)
        (by rw [List.length_reverse, hX_len]; exact hp4) hrevX_bc
  · have hp5 : 5 ≤ p := by omega
    by_cases hdvd : k ∣ p
    · rcases hdvd with ⟨c, rfl⟩
      have hc1 : 1 ≤ c := by by_contra hc0; simp [show c = 0 by omega] at hp_pos
      have hp_ck : k * c = c * k := Nat.mul_comm k c
      rw [hp_ck] at hp_per h3p
      have hhead : ∀ a b : Bool,
          ((clipFactorMorph v).mapLetter a)[0]'(by rw [hunif]; omega) =
            ((clipFactorMorph v).mapLetter b)[0]'(by rw [hunif]; omega) → a = b :=
        fun a b heq ↦ clipFactorMorph_mapLetter_inj_at v (by rw [hv_len]; omega) heq
      have hlast : ∀ a b : Bool,
          ((clipFactorMorph v).mapLetter a)[k - 1]'(by
              rw [hunif]; exact Nat.sub_lt (by omega) Nat.one_pos) =
            ((clipFactorMorph v).mapLetter b)[k - 1]'(by
              rw [hunif]; exact Nat.sub_lt (by omega) Nat.one_pos) → a = b :=
        fun a b heq ↦ clipFactorMorph_mapLetter_inj_at v (by rw [hv_len]; omega) heq
      obtain ⟨u, hu_inf, hu_per, hU_le⟩ := dvd_period_reduction_sync (by omega : 1 ≤ k)
        (clipFactorMorph v) hunif hhead hlast hfull hc1 hp_per (by omega : 2 * (c * k) < U.length)
      have hu_len : 3 * c ≤ u.length := by nlinarith
      rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw_cf
      apply hw_cf u hu_inf c hu_per
      rw [le_div_iff₀ (by exact_mod_cast hc1 : (0 : ℝ) < c)]
      exact_mod_cast hu_len
    · have hne_pk : p ≠ k := fun heq ↦ hdvd (by rw [heq])
      rcases lt_or_gt_of_ne hne_pk with hpk | hkp
      · have hfull_rev : suff.reverse ++ U.reverse ++ pref.reverse =
            (clipFactorMorph v.reverse).expand w.reverse := by
          rw [clipFactorMorph_reverse, WordMorphism.expand_reverse, ← hfull]
          simp [List.append_assoc]
        have h2p5 : 2 * p + 5 ≤ U.reverse.length := by rw [List.length_reverse]; omega
        have hvr_ovf := isOverlapFreeWord_reverse hv_ovf
        have hno0_vr : ¬ ([false, false, true, false, false] <:+: v.reverse) := fun h ↦
          hz0 (by simpa using List.reverse_infix.mpr h)
        have hno1_vr : ¬ ([true, true, false, true, true] <:+: v.reverse) := fun h ↦
          hz1 (by simpa using List.reverse_infix.mpr h)
        obtain ⟨i, M, hi5, hM, hMi⟩ := exists_marker_in_long_periodic hvr_ovf hp_vr
          (Or.inl hs_vr) hfull_rev hp_per.reverse h2p5
        have hlen_W : suff.reverse.length + U.reverse.length + pref.reverse.length =
            ((clipFactorMorph v.reverse).expand w.reverse).length := by
          simpa [List.length_append, Nat.add_assoc] using congrArg List.length hfull_rev
        have hM_shift : ∀ {j : ℕ} (hj : j + 5 ≤ U.reverse.length),
            (∀ t (ht : t < 5), U.reverse[j + t]'(by omega) = U.reverse[i + t]'(by omega)) →
              (suff.reverse.length + j + markerShift M) % k = 0 := by
          intro j hj hget
          have hMj : (U.reverse.drop j).take 5 = M := by
            rw [← hMi]
            refine List.ext_getElem
              (by rw [List.length_take, List.length_drop, List.length_take, List.length_drop]
                  omega)
              fun t ht₁ _ ↦ ?_
            have ht5 : t < 5 := by simp only [List.length_take] at ht₁; omega
            simp only [List.getElem_take, List.getElem_drop]; exact hget t ht5
          have hmod := marker_pos_mod_eq hvr_ovf hno0_vr hno1_vr hp_vr (Or.inl hs_vr) hM
            (by rw [← hlen_W, List.length_reverse]; omega)
            ((drop_take_infix_eq hfull_rev hj).symm.trans hMj)
          simpa only [List.length_reverse, hv_len] using hmod
        have hs1 := hM_shift hi5 fun _ _ ↦ rfl
        have hper_rev := hp_per.reverse
        have hs2 : ∃ s₂ : ℕ, (s₂ + markerShift M) % k = 0 ∧
            (s₂ + p = suff.reverse.length + i ∨ suff.reverse.length + i + p = s₂) := by
          by_cases hpi : p ≤ i
          · exact ⟨suff.reverse.length + (i - p), hM_shift (by omega) fun t ht ↦ by
              simpa [show i - p + t + p = i + t by omega] using
                hper_rev.getElem_eq_add (i := i - p + t) (by omega), Or.inl (by omega)⟩
          · exact ⟨suff.reverse.length + (i + p), hM_shift (by omega) fun t ht ↦ by
              simpa [show i + t + p = i + p + t by omega] using
                (hper_rev.getElem_eq_add (i := i + t) (by omega)).symm, Or.inr (by omega)⟩
        rcases hs2 with ⟨s₂, hs2_mod, hrel⟩
        have hd1 : k ∣ suff.reverse.length + i + markerShift M := Nat.dvd_of_mod_eq_zero hs1
        have hd2 : k ∣ s₂ + markerShift M := Nat.dvd_of_mod_eq_zero hs2_mod
        rcases hrel with hrel | hrel
        · exact hdvd ((Nat.dvd_add_right hd2).mp (by
            rw [show suff.reverse.length + i + markerShift M = (s₂ + markerShift M) + p by omega]
              at hd1
            exact hd1))
        · exact hdvd ((Nat.dvd_add_right hd1).mp (by
            rw [show s₂ + markerShift M = (suff.reverse.length + i + markerShift M) + p by omega]
              at hd2
            exact hd2))
      · set s := p - k
        have hs1 : 1 ≤ s := by omega
        have h3s : 3 * s ≤ k := by omega
        have hpref_le : pref.length ≤ k := by omega
        have hsuff_le : suff.length ≤ k - 3 * s := by omega
        have hmatch_j : ∀ {j : ℕ} (hj : j < k - s),
            xor (w[1]'(by omega)) (v[j]'(by rw [hv_len]; omega)) =
              xor (w[2]'(by omega)) (v[s + j]'(by rw [hv_len]; omega)) := by
          intro j hj
          have hU1 : k + j - pref.length < U.length := by omega
          have hU2 : k + j - pref.length + p < U.length := by omega
          have hW1 : 1 * k + j < ((clipFactorMorph v).expand w).length := by
            rw [hunif.length_expand, hw4]; omega
          have hW2 : 2 * k + (s + j) < ((clipFactorMorph v).expand w).length := by
            rw [hunif.length_expand, hw4]; omega
          have heq := hp_per.getElem_eq_add hU2
          rw [getElem_infix_eq_twisted hfull hU1 hW1 (by omega),
            getElem_infix_eq_twisted hfull hU2 hW2 (by omega),
            getElem_expand_of_isUniform hunif w (1 * k + j) 1 j hW1 (by omega) (by omega) rfl,
            getElem_expand_of_isUniform hunif w (2 * k + (s + j)) 2 (s + j) hW2
              (by omega) (by omega) rfl,
            getElem_clipFactorMorph_mapLetter, getElem_clipFactorMorph_mapLetter] at heq
          exact heq
        by_cases hw12 : w[1]'(by omega) = w[2]'(by omega)
        · have hv_per : List.HasBoundedPeriod v s := by
            rw [List.hasBoundedPeriod_iff_getElem]
            refine ⟨hs1, by omega, fun j hj ↦ ?_⟩
            have hj' : j < k - s := by rw [hv_len] at hj; omega
            have hm := hmatch_j hj'
            rw [hw12] at hm
            have hv_eq := Bool.xor_right_inj.mp hm
            simpa only [Nat.add_comm s j] using hv_eq
          have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree hv_ovf hv_per
          rw [hv_len] at hle; omega
        · have hw_not : w[2]'(by omega) = !(w[1]'(by omega)) := by
            revert hw12; generalize w[1]'(by omega) = b1; generalize w[2]'(by omega) = b2
            cases b1 <;> cases b2 <;> decide
          refine hno01 (k - s) ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
          have hm := hmatch_j hj
          rw [hw_not] at hm
          have hnot : v[j]'(by rw [hv_len]; omega) = !(v[s + j]'(by rw [hv_len]; omega)) := by
            revert hm
            generalize w[1]'(by omega) = b1
            generalize v[j]'(by rw [hv_len]; omega) = x1
            generalize v[s + j]'(by rw [hv_len]; omega) = x2
            cases b1 <;> cases x1 <;> cases x2 <;> decide
          have hvj : v[j]'(by rw [hv_len]; omega) = z j := by simp [v, List.getElem_infPrefix]
          have hvs : v[s + j]'(by rw [hv_len]; omega) = z (k - (k - s) + j) := by
            simp only [v, List.getElem_infPrefix, show k - (k - s) + j = s + j by omega]
          rw [← hvj, ← hvs]; exact hnot

/-- Verification of Kobayashi's conditions `(a)`, `(b1)`, `(b2)`, `(b3)`, and `(c)` (for
`0010`, `0100`, `0011`, `0101`, `0110`) on `fSeqMorph k` for `k ≡ 1, 5 (mod 12)` (`thm6a`). -/
theorem thm6a_walnut_check {k : ℕ} (hk : k % 12 = 1 ∨ k % 12 = 5) :
    IsUniformMorphism k (fSeqMorph k) ∧
      (∀ b : Bool, ∀ p : ℕ, List.HasBoundedPeriod ((fSeqMorph k).mapLetter b) p → k < 2 * p) ∧
      (∀ a b : Bool, a ≠ b →
        ((fSeqMorph k).mapLetter a).head? ≠ ((fSeqMorph k).mapLetter b).head?) ∧
      (∀ a b : Bool, a ≠ b →
        ((fSeqMorph k).mapLetter a).getLast? ≠ ((fSeqMorph k).mapLetter b).getLast?) ∧
      (∀ a b : Bool, ∀ u v v' : List Bool, a ≠ b →
        (fSeqMorph k).mapLetter a = u ++ v → (fSeqMorph k).mapLetter b = v' ++ u →
        k ≤ 2 * u.length → v = v') ∧
      (∀ w ∈ ([[false, false, true, false], [false, true, false, false],
          [false, false, true, true], [false, true, false, true],
          [false, true, true, false]] : List (List Bool)),
        IsExtPowerFreeWord (ExtReal.ofReal 3) ((fSeqMorph k).expand w)) := by
  have hk1 : 1 ≤ k := by omega
  have hodd : k % 2 = 1 := by omega
  have hk3 : k % 3 ≠ 0 := by omega
  have hno00 : ¬ (1 ≤ k ∧ ∃ i : ℕ, k = 2 * i ∧ ∀ j < i, xSeq j = xSeq (i + j)) := by
    rintro ⟨_, i, rfl, _⟩; omega
  have hno01 : ∀ i : ℕ,
      ¬ (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, xSeq j = !(xSeq (k - i + j))) := by
    intro i hcond
    obtain ⟨n, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := x_pref_suff_01_iff.mp hcond
    · have h2p : 2 ^ (2 * n + 1) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
      omega
    · have hpow4 : ∀ m : ℕ, (4 ^ m) % 3 = 1 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
      have hmod3 : (2 ^ (2 * n + 1) + 1) % 3 = 0 := by
        rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl, Nat.add_mod, Nat.mul_mod, hpow4 n]
      omega
  refine ⟨isUniformMorphism_fSeqMorph k, ?_, ?_, ?_, ?_, fun w hw ↦ ?_⟩
  · rw [fSeqMorph_def]; exact kobayashi_a_of_overlapFree_pref hk1 isOverlapFreeInf_xSeq hno00
  · rw [fSeqMorph_def]; exact kobayashi_b1_of_pref hk1 xSeq_zero
  · rw [fSeqMorph_def]; exact kobayashi_b2_of_pref hk1
  · rw [fSeqMorph_def]; exact kobayashi_b3_of_overlapFree_pref hk1 hno01
  · rcases eq_or_ne k 1 with rfl | hk1_ne
    · have hid : fSeqMorph 1 = WordMorphism.id := by
        apply WordMorphism.ext; funext b; cases b <;>
          simp [WordMorphism.id_mapLetter, List.infPrefix_one, xSeq_zero, List.bitCompl_def]
      rw [hid, WordMorphism.expand_id]
      exact isCubefreeWord_walnut_five w hw
    · have hk5 : 5 ≤ k := by omega
      have hshape := hasClippedCubefreeShape_infPrefix_xSeq hk5 (by omega : k % 4 = 1)
      have hpre : [false, true, false, false] <+: List.infPrefix xSeq k := by
        have h4 : List.infPrefix xSeq 4 = [false, true, false, false] := by
          have ht2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
          simp [List.infPrefix_def, List.range_succ, TauCeti.thueMorse_zero,
            TauCeti.thueMorse_one, ht2]
        exact h4 ▸ List.infPrefix_prefix_of_le (by omega)
      have hsuf : [false, true, true, false] <:+ List.infPrefix xSeq k ∨
          [true, false, false, true] <:+ List.infPrefix xSeq k := by
        rw [hasClippedCubefreeShape_iff] at hshape
        rcases hshape with ⟨hp, _⟩ | ⟨_, hs⟩
        · exfalso
          rcases hp with hp | hp <;>
            exact absurd ((List.prefix_iff_eq_take.mp hp).trans
              (List.prefix_iff_eq_take.mp hpre).symm) (by decide)
        · exact hs
      have hw4 : w.length = 4 := by
        rcases (by simpa using hw : w = [false, false, true, false] ∨
            w = [false, true, false, false] ∨ w = [false, false, true, true] ∨
            w = [false, true, false, true] ∨ w = [false, true, true, false]) with
          rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [fSeqMorph_def]
      exact expand_four_cubefree_of_shapeB hk5 isOverlapFreeInf_xSeq
        (fun h ↦ not_infix_00100_xSeq ((List.isFactorOfInf_infPrefix xSeq k).of_infix h))
        (fun h ↦ not_infix_11011_xSeq ((List.isFactorOfInf_infPrefix xSeq k).of_infix h))
        hpre hsuf hno01 hw4 (isCubefreeWord_walnut_five w hw)

/-- Verification of Kobayashi's conditions `(a)`, `(b1)`, `(b2)`, `(b3)`, and `(c)` (for
`0010`, `0100`, `0011`, `0101`, `0110`) on `gSeqMorph k` for `k ≡ 7, 11 (mod 12)` (`thm6b`). -/
theorem thm6b_walnut_check {k : ℕ} (hk : k % 12 = 7 ∨ k % 12 = 11) :
    IsUniformMorphism k (gSeqMorph k) ∧
      (∀ b : Bool, ∀ p : ℕ, List.HasBoundedPeriod ((gSeqMorph k).mapLetter b) p → k < 2 * p) ∧
      (∀ a b : Bool, a ≠ b →
        ((gSeqMorph k).mapLetter a).head? ≠ ((gSeqMorph k).mapLetter b).head?) ∧
      (∀ a b : Bool, a ≠ b →
        ((gSeqMorph k).mapLetter a).getLast? ≠ ((gSeqMorph k).mapLetter b).getLast?) ∧
      (∀ a b : Bool, ∀ u v v' : List Bool, a ≠ b →
        (gSeqMorph k).mapLetter a = u ++ v → (gSeqMorph k).mapLetter b = v' ++ u →
        k ≤ 2 * u.length → v = v') ∧
      (∀ w ∈ ([[false, false, true, false], [false, true, false, false],
          [false, false, true, true], [false, true, false, true],
          [false, true, true, false]] : List (List Bool)),
        IsExtPowerFreeWord (ExtReal.ofReal 3) ((gSeqMorph k).expand w)) := by
  have hk1 : 1 ≤ k := by omega
  have hno00 : ¬ (1 ≤ k ∧ ∃ i : ℕ, k = 2 * i ∧ ∀ j < i, ySeq j = ySeq (i + j)) := by
    rintro ⟨_, i, rfl, _⟩; omega
  have hno01 : ∀ i : ℕ,
      ¬ (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, ySeq j = !(ySeq (k - i + j))) := by
    intro i hcond
    rcases y_pref_suff_01_iff.mp hcond with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  refine ⟨isUniformMorphism_gSeqMorph k, ?_, ?_, ?_, ?_, fun w hw ↦ ?_⟩
  · rw [gSeqMorph_def]; exact kobayashi_a_of_overlapFree_pref hk1 isOverlapFreeInf_ySeq hno00
  · rw [gSeqMorph_def]; exact kobayashi_b1_of_pref hk1 ySeq_zero
  · rw [gSeqMorph_def]; exact kobayashi_b2_of_pref hk1
  · rw [gSeqMorph_def]; exact kobayashi_b3_of_overlapFree_pref hk1 hno01
  · have hk7 : 7 ≤ k := by omega
    have hshape := hasClippedCubefreeShape_infPrefix_ySeq hk7 (by omega : k % 4 = 3)
    have hpre : [false, true, false, false] <+: List.infPrefix ySeq k :=
      (by decide : List.infPrefix ySeq 4 = [false, true, false, false]) ▸
        List.infPrefix_prefix_of_le (by omega)
    have hsuf : [false, true, true, false] <:+ List.infPrefix ySeq k ∨
        [true, false, false, true] <:+ List.infPrefix ySeq k := by
      rw [hasClippedCubefreeShape_iff] at hshape
      rcases hshape with ⟨hp, _⟩ | ⟨_, hs⟩
      · exfalso
        rcases hp with hp | hp <;>
          exact absurd ((List.prefix_iff_eq_take.mp hp).trans
            (List.prefix_iff_eq_take.mp hpre).symm) (by decide)
      · exact hs
    have hw4 : w.length = 4 := by
      rcases (by simpa using hw : w = [false, false, true, false] ∨
          w = [false, true, false, false] ∨ w = [false, false, true, true] ∨
          w = [false, true, false, true] ∨ w = [false, true, true, false]) with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [gSeqMorph_def]
    exact expand_four_cubefree_of_shapeB (by omega : 5 ≤ k) isOverlapFreeInf_ySeq
      (fun h ↦ not_infix_00100_ySeq ((List.isFactorOfInf_infPrefix ySeq k).of_infix h))
      (fun h ↦ not_infix_11011_ySeq ((List.isFactorOfInf_infPrefix ySeq k).of_infix h))
      hpre hsuf hno01 hw4 (isCubefreeWord_walnut_five w hw)

private lemma isCubefree_expand_le_four_of_walnut_five {v : List Bool}
    (hc : ∀ w ∈ ([[false, false, true, false], [false, true, false, false],
        [false, false, true, true], [false, true, false, true],
        [false, true, true, false]] : List (List Bool)),
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand w)) :
    ∀ x : List Bool, (x.length : ℤ) ≤ ExtReal.ceil (ExtReal.ofReal 3) + 1 →
      IsExtPowerFreeWord (ExtReal.ofReal 3) x →
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand x) := by
  intro x hxlen hxfree
  have hx4 : x.length ≤ 4 := by
    simp only [ExtReal.ceil_ofReal] at hxlen
    have hceil : (⌈(3 : ℝ)⌉ : ℤ) = 3 := by norm_num
    rw [hceil] at hxlen; exact_mod_cast hxlen
  have f0010 := hc [false, false, true, false] (by simp)
  have f0100 := hc [false, true, false, false] (by simp)
  have f0011 := hc [false, false, true, true] (by simp)
  have f0101 := hc [false, true, false, true] (by simp)
  have f0110 := hc [false, true, true, false] (by simp)
  have lift : ∀ u : List Bool,
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand u) →
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand u.bitCompl) :=
    fun u hu ↦ by rwa [clipFactorMorph_expand_bitCompl, isExtPowerFreeWord_bitCompl_iff]
  have hfour (u : List Bool) (hu4 : u.length = 4)
      (huc : IsExtPowerFreeWord (ExtReal.ofReal 3) u) :
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand u) := by
    have hno_cube : ∀ a : Bool, ¬ ([a, a, a] <+: u) ∧ ¬ ([a, a, a] <:+ u) := by
      intro a; rw [isExtPowerFreeWord_three_iff] at huc
      exact ⟨fun hp ↦ huc [a] (by simp) (by simpa using hp.isInfix),
        fun hs ↦ huc [a] (by simp) (by simpa using hs.isInfix)⟩
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩ <;> try (simp at hu4; done)
    cases a <;> cases b <;> cases c <;> cases d
    · exact absurd ⟨[false], rfl⟩ (hno_cube false).1
    · exact absurd ⟨[true], rfl⟩ (hno_cube false).1
    · exact f0010
    · exact f0011
    · exact f0100
    · exact f0101
    · exact f0110
    · exact absurd ⟨[false], rfl⟩ (hno_cube true).2
    · exact absurd ⟨[true], rfl⟩ (hno_cube false).2
    · exact lift [false, true, true, false] f0110
    · exact lift [false, true, false, true] f0101
    · exact lift [false, true, false, false] f0100
    · exact lift [false, false, true, true] f0011
    · exact lift [false, false, true, false] f0010
    · exact absurd ⟨[false], rfl⟩ (hno_cube true).1
    · exact absurd ⟨[true], rfl⟩ (hno_cube true).1
  have hpad (p : List Bool) (hp4 : p.length = 4)
      (hpc : IsExtPowerFreeWord (ExtReal.ofReal 3) p) (hpre : x <+: p) :
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((clipFactorMorph v).expand x) :=
    (hfour p hp4 hpc).of_infix ((clipFactorMorph v).expand_prefix_of_prefix hpre).isInfix
  have cf0010 : IsExtPowerFreeWord (ExtReal.ofReal 3) [false, false, true, false] :=
    isCubefreeWord_walnut_five [false, false, true, false] (by simp)
  have cf0101 : IsExtPowerFreeWord (ExtReal.ofReal 3) [false, true, false, true] :=
    isCubefreeWord_walnut_five [false, true, false, true] (by simp)
  have cf0110 : IsExtPowerFreeWord (ExtReal.ofReal 3) [false, true, true, false] :=
    isCubefreeWord_walnut_five [false, true, true, false] (by simp)
  have cf1010 : IsExtPowerFreeWord (ExtReal.ofReal 3) [true, false, true, false] :=
    isExtPowerFreeWord_bitCompl_iff.mpr cf0101
  have cf1101 : IsExtPowerFreeWord (ExtReal.ofReal 3) [true, true, false, true] :=
    isExtPowerFreeWord_bitCompl_iff.mpr cf0010
  have cf1001 : IsExtPowerFreeWord (ExtReal.ofReal 3) [true, false, false, true] :=
    isExtPowerFreeWord_bitCompl_iff.mpr cf0110
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩
  · exact hpad [false, false, true, false] rfl cf0010 ⟨[false, false, true, false], rfl⟩
  · exact hpad [a, !a, a, !a] rfl (by cases a <;> [exact cf0101; exact cf1010])
      ⟨[!a, a, !a], rfl⟩
  · exact hpad [a, b, !b, b] rfl (by
      cases a <;> cases b <;>
        first | exact cf0010 | exact cf0101 | exact cf1010 | exact cf1101)
      ⟨[!b, b], rfl⟩
  · have h3_not : ¬ (a = b ∧ b = c) := by
      rintro ⟨rfl, rfl⟩
      exact (isExtPowerFreeWord_three_iff.mp hxfree) [a] (by simp) (List.infix_refl _)
    exact hpad [a, b, c, !c] rfl (by
      cases a <;> cases b <;> cases c <;>
        first | exact absurd ⟨rfl, rfl⟩ h3_not | exact cf0010 | exact cf0101 |
          exact cf0110 | exact cf1001 | exact cf1010 | exact cf1101) ⟨[!c], rfl⟩
  · exact hfour [a, b, c, d] rfl hxfree
  · simp only [List.length_cons] at hx4; omega

/-- For `k ≡ 1, 5 (mod 12)`, `fSeqMorph k` is cubefree (`3`-free), proved via `kobayashi_bool`
and `thm6a_walnut_check`. -/
theorem isCubefree_fSeqMorph_mod_twelve {k : ℕ} (hk : k % 12 = 1 ∨ k % 12 = 5) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (fSeqMorph k) := by
  obtain ⟨hunif, hexp, hb1, hb2, hb3, hc⟩ := thm6a_walnut_check hk
  have hα : ExtReal.ofReal 2 < ExtReal.ofReal 3 := by
    simp only [ExtReal.ofReal_lt_ofReal]; norm_num
  have hc' : ∀ x : List Bool, (x.length : ℤ) ≤ ExtReal.ceil (ExtReal.ofReal 3) + 1 →
      IsExtPowerFreeWord (ExtReal.ofReal 3) x →
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((fSeqMorph k).expand x) := by
    rw [fSeqMorph_def] at hc ⊢
    exact isCubefree_expand_le_four_of_walnut_five hc
  exact kobayashi_bool hα (by omega : 1 ≤ k) (fSeqMorph k) hunif hexp
    (hb1 false true (by decide)) (hb2 false true (by decide))
    (fun u v v' hu hv h2u ↦ hb3 false true u v v' (by decide) hu hv h2u)
    (fun u v v' hu hv h2u ↦ hb3 true false u v v' (by decide) hu hv h2u) hc'

/-- For `k ≡ 7, 11 (mod 12)`, `gSeqMorph k` is cubefree (`3`-free), proved via `kobayashi_bool`
and `thm6b_walnut_check`. -/
theorem isCubefree_gSeqMorph_mod_twelve {k : ℕ} (hk : k % 12 = 7 ∨ k % 12 = 11) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (gSeqMorph k) := by
  obtain ⟨hunif, hexp, hb1, hb2, hb3, hc⟩ := thm6b_walnut_check hk
  have hα : ExtReal.ofReal 2 < ExtReal.ofReal 3 := by
    simp only [ExtReal.ofReal_lt_ofReal]; norm_num
  have hc' : ∀ x : List Bool, (x.length : ℤ) ≤ ExtReal.ceil (ExtReal.ofReal 3) + 1 →
      IsExtPowerFreeWord (ExtReal.ofReal 3) x →
      IsExtPowerFreeWord (ExtReal.ofReal 3) ((gSeqMorph k).expand x) := by
    rw [gSeqMorph_def] at hc ⊢
    exact isCubefree_expand_le_four_of_walnut_five hc
  exact kobayashi_bool hα (by omega : 1 ≤ k) (gSeqMorph k) hunif hexp
    (hb1 false true (by decide)) (hb2 false true (by decide))
    (fun u v v' hu hv h2u ↦ hb3 false true u v v' (by decide) hu hv h2u)
    (fun u v v' hu hv h2u ↦ hb3 true false u v v' (by decide) hu hv h2u) hc'

private lemma exists_two_three_coprime_factor {k : ℕ} (hk : 1 ≤ k) :
    ∃ a b c : ℕ, k = 2 ^ a * 3 ^ b * c ∧ (c % 6 = 1 ∨ c % 6 = 5) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h2 : 2 ∣ k
    · rcases h2 with ⟨m, rfl⟩
      obtain ⟨a, b, c, hm, hc⟩ := ih m (by omega) (by omega)
      refine ⟨a + 1, b, c, ?_, hc⟩
      rw [hm, pow_succ']; ring
    · by_cases h3 : 3 ∣ k
      · rcases h3 with ⟨m, rfl⟩
        obtain ⟨a, b, c, hm, hc⟩ := ih m (by omega) (by omega)
        refine ⟨a, b + 1, c, ?_, hc⟩
        rw [hm, pow_succ']; ring
      · exact ⟨0, 0, k, by simp, by omega⟩

private lemma isUniformMorphism_rhoMorph_pow (b : ℕ) :
    IsUniformMorphism (3 ^ b) (rhoMorph.pow b) := by
  induction b with
  | zero => intro x; simp [WordMorphism.pow_zero]
  | succ b ih =>
    rw [WordMorphism.pow_succ, pow_succ']
    exact isUniformMorphism_comp isUniformMorphism_rhoMorph ih

private lemma uniform_comp_tm_rho_cubefree {k a b c : ℕ} (hkc : k = 2 ^ a * 3 ^ b * c)
    {h : WordMorphism Bool} (hunif : IsUniformMorphism c h)
    (hcf : IsExtPowerFreeMorphism (ExtReal.ofReal 3) h) :
    ∃ H : WordMorphism Bool, IsUniformMorphism k H ∧
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) H := by
  have htm3 : IsExtPowerFreeMorphism (ExtReal.ofReal 3) tmMorph :=
    tmMorph_extPowerFree (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
  refine ⟨(tmMorph.pow a).comp ((rhoMorph.pow b).comp h), ?_, ?_⟩
  · rw [hkc, mul_assoc]
    exact isUniformMorphism_comp (isUniformMorphism_tmMorph_pow a)
      (isUniformMorphism_comp (isUniformMorphism_rhoMorph_pow b) hunif)
  · exact (htm3.pow a).comp ((isCubefree_rhoMorph.pow b).comp hcf)

/-- Second proof of Theorem `t:3free_lengths` (`arxiv3.tex`, Section 3.3): for every `k ≥ 1`,
there exists a `k`-uniform cubefree binary morphism of the form `μ^a ∘ ρ^b ∘ f_c` or
`μ^a ∘ ρ^b ∘ g_c`. -/
theorem exists_cubefree_uniform_binary_twisted {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : WordMorphism Bool, IsUniformMorphism k h ∧
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  obtain ⟨a, b, c, hkc, hc6⟩ := exists_two_three_coprime_factor hk
  rcases (by omega : (c % 12 = 1 ∨ c % 12 = 5) ∨ (c % 12 = 7 ∨ c % 12 = 11)) with hcf | hcg
  · exact uniform_comp_tm_rho_cubefree hkc (isUniformMorphism_fSeqMorph c)
      (isCubefree_fSeqMorph_mod_twelve hcf)
  · exact uniform_comp_tm_rho_cubefree hkc (isUniformMorphism_gSeqMorph c)
      (isCubefree_gSeqMorph_mod_twelve hcg)

end MorphismCubefreeness

end Papers.arxiv_2310_15064

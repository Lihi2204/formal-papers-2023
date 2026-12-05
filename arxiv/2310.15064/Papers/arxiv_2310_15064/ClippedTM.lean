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
public import Papers.arxiv_2310_15064.TruncatedTMLemmas

/-!
# Clipped Thue–Morse Theorems (`t:TMfact3free`, `t:comp3free`, and `t:3free_lengths`)

This module formalizes Section 2.2 (Theorems `t:TMfact3free` and `t:comp3free`, plus the first
proof of Theorem `t:3free_lengths`) and the odd-length `(3 - 1 / m)⁺`-free clipped Thue–Morse
construction from Section 2.3 of Shallit, Shur, and Zorcic, *Power-free complementary binary
morphisms* (`arXiv:2310.15064`), inside `namespace Papers.arxiv_2310_15064` under standard Lean
axioms:

1. `not_cubefree_clipTM_three_mul_two_pow` and `exists_cubefree_clipTM_iff` (Theorem
   `t:TMfact3free`), including the residue-mod-8 cases and the `k = 22` witness
   `not_cubefree_clipTM_twenty_two_shift_erratum` showing that Theorem `t:TMfact3free` (b)
   requires the `(m - 5) * 2 ^ n` / `(m - 4) * 2 ^ n` shift when `n ≥ 1`.
2. `exists_almostThreeFree_odd_clipTM`: `(3 - 1 / m)⁺`-freeness of clipped Thue–Morse morphisms
   for odd `m ≥ 5` (Section 2.3).
3. `no_cubefree_complementary_three`, `no_cubefree_complementary_six`, and
   `exists_cubefree_complementary_iff` (Theorem `t:comp3free`).
4. `exists_cubefree_uniform_binary` (first proof of Theorem `t:3free_lengths`).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Proof of Theorem `t:TMfact3free` and `(3 - 1 / m)⁺`-Freeness for Odd `m ≥ 5` -/

section TheoremTMFact3Free

private lemma clipFactorMorph_tmMorph_pow_expand (n : ℕ) (u : List Bool) :
    clipFactorMorph ((tmMorph.pow n).expand u) =
      (tmMorph.pow n).comp (clipFactorMorph u) := by
  apply WordMorphism.ext; funext b; cases b
  · simp [WordMorphism.comp_mapLetter]
  · simp [WordMorphism.comp_mapLetter, tmMorph_pow_expand_bitCompl]

private lemma not_isCubefree_clipFactorMorph_length_three_or_six {n : ℕ} (hn : n = 3 ∨ n = 6)
    {v : List Bool} (hv : v.length = n) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  have hdec : ((wordsOfLen (n - 1)).map (false :: ·)).all (fun u ↦
      [[false, false], [false, true], [true, false]].any fun x ↦
        hasCubeRangeBool (u.length * 2 / 3) ((clipFactorMorph u).expand x)) = true := by
    rcases hn with rfl | rfl <;> decide
  have check_half : ∀ u : List Bool, u ∈ (wordsOfLen (n - 1)).map (false :: ·) →
      ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph u) := by
    intro u hu hfree; have h1 := List.all_eq_true.mp hdec u hu
    rw [List.any_eq_true] at h1; rcases h1 with ⟨x, hx, hcube⟩
    have hx_cf : IsExtPowerFreeWord (ExtReal.ofReal 3) x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact cubefree_ff; exact cubefree_ft; exact cubefree_tf]
    exact not_isCubefreeWord_of_hasCubeRangeBool_true hcube (hfree x hx_cf)
  rcases v with _ | ⟨b, vs⟩
  · rcases hn with rfl | rfl <;> simp at hv
  · have hvs : vs.length = n - 1 := by
      simp only [List.length_cons] at hv; rcases hn with rfl | rfl <;> omega
    cases b
    · exact check_half (false :: vs) (List.mem_map.mpr ⟨vs, mem_wordsOfLen _ vs hvs, rfl⟩)
    · have hc := check_half (false :: vs.bitCompl)
        (List.mem_map.mpr ⟨vs.bitCompl, mem_wordsOfLen _ _ (by simp [hvs]), rfl⟩)
      intro hfree; apply hc
      have heq : false :: vs.bitCompl = (true :: vs).bitCompl := by simp [List.bitCompl_cons]
      rwa [heq, clipFactorMorph_bitCompl, isExtPowerFreeMorphism_comp_thetaMorph_iff]

private lemma not_isCubefree_clipFactorMorph_of_length_three_mul_two_pow :
    ∀ (n : ℕ) {v : List Bool}, List.IsFactorOfInf v TauCeti.thueMorse → v.length = 3 * 2 ^ n →
      ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v)
  | 0, _, _, hlen =>
    not_isCubefree_clipFactorMorph_length_three_or_six (Or.inl rfl) (by simpa using hlen)
  | 1, _, _, hlen =>
    not_isCubefree_clipFactorMorph_length_three_or_six (Or.inr rfl) (by simpa using hlen)
  | n + 2, v, hv, hlen => by
    obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp hv
    have hs_slice : v = List.infSlice TauCeti.thueMorse s (3 * 2 ^ (n + 2)) := hlen ▸ hs.symm
    have h4pow : 4 ≤ 2 ^ (n + 2) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ n + 2)
    have h4 : 4 ≤ v.length := by omega
    have hget : ∀ i (hi : i < v.length), v[i]'hi = TauCeti.thueMorse (s + i) := fun i hi ↦ by
      have hq := congrArg (·[i]?) hs
      rw [List.getElem?_eq_getElem hi, List.getElem?_infSlice,
        ite_eq_left_iff.mpr (by intro h; exact absurd hi h)] at hq
      exact (Option.some.inj hq).symm
    rcases (by omega : s % 2 = 0 ∨ s % 4 = 1 ∨ s % 4 = 3) with h_ev | h1 | h3
    · have hv_eq : v = (tmMorph.pow 1).expand
          (List.infSlice TauCeti.thueMorse (s / 2) (3 * 2 ^ (n + 1))) := by
        rw [hs_slice, show s = (s / 2) * 2 by omega,
          show 3 * 2 ^ (n + 2) = (3 * 2 ^ (n + 1)) * 2 by rw [pow_succ]; ring]
        simpa using infSlice_thueMorse_mul_two_pow_mul (s / 2) (3 * 2 ^ (n + 1)) 1
      have hu_free := not_isCubefree_clipFactorMorph_of_length_three_mul_two_pow (n + 1)
        (v := List.infSlice TauCeti.thueMorse (s / 2) (3 * 2 ^ (n + 1)))
        (List.isFactorOfInf_infSlice _ _ _) (List.length_infSlice _ _ _)
      intro hfree; apply hu_free; rw [isExtPowerFreeMorphism_iff] at hfree ⊢; intro w hw
      have hw' := hfree w hw
      rw [hv_eq, clipFactorMorph_tmMorph_pow_expand, WordMorphism.pow_one,
        WordMorphism.expand_comp, isExtPowerFreeWord_three_iff] at hw'
      rw [isExtPowerFreeWord_three_iff]; intro z hz hinf
      exact hw' (tmMorph.expand z) (fun hnil ↦ hz (by
        have := congrArg List.length hnil
        simp only [isUniformMorphism_tmMorph.length_expand, List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)))
        (by rw [← WordMorphism.expand_append, ← WordMorphism.expand_append]
            exact tmMorph.expand_infix_of_infix hinf)
    · set q := s / 4
      have hv0 : v[0]'(by omega) = !(TauCeti.thueMorse q) := by
        rw [hget 0 (by omega), Nat.add_zero, show s = q * 2 ^ 2 + 1 by omega,
          ThueMorse.thueMorse_mul_two_pow_add (by decide : 1 < 2 ^ 2), TauCeti.thueMorse_one]; simp
      have hv1 : v[1]'(by omega) = !(TauCeti.thueMorse q) := by
        rw [hget 1 (by omega), show s + 1 = q * 2 ^ 2 + 2 by omega,
          ThueMorse.thueMorse_mul_two_pow_add (by decide : 2 < 2 ^ 2),
          show (2 : ℕ) = 2 ^ 1 by rfl, TauCeti.thueMorse_two_pow]; simp
      have hv2 : v.take 2 = [!(TauCeti.thueMorse q), !(TauCeti.thueMorse q)] := by
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        rcases j with _ | _ | j'
        · simpa using hv0
        · simpa using hv1
        · simp at hj
      exact not_isCubefree_clipFactorMorph_of_prefix_or_suffix
        ⟨_, Or.inl ⟨v.drop 2, by rw [← hv2, List.take_append_drop]⟩⟩
    · set q' := (s + 3 * 2 ^ (n + 2) - 2) / 4
      have hmod1 : (s + 3 * 2 ^ (n + 2) - 2) % 4 = 1 := by
        have : 4 ∣ 3 * 2 ^ (n + 2) := by
          rw [pow_add, pow_two]; exact dvd_mul_of_dvd_right (dvd_mul_left 4 _) _
        omega
      have hv_pen : v[v.length - 2]'(by omega) = !(TauCeti.thueMorse q') := by
        rw [hget (v.length - 2) (by omega), show s + (v.length - 2) = q' * 2 ^ 2 + 1 by omega,
          ThueMorse.thueMorse_mul_two_pow_add (by decide : 1 < 2 ^ 2), TauCeti.thueMorse_one]; simp
      have hv_last : v[v.length - 1]'(by omega) = !(TauCeti.thueMorse q') := by
        rw [hget (v.length - 1) (by omega), show s + (v.length - 1) = q' * 2 ^ 2 + 2 by omega,
          ThueMorse.thueMorse_mul_two_pow_add (by decide : 2 < 2 ^ 2),
          show (2 : ℕ) = 2 ^ 1 by rfl, TauCeti.thueMorse_two_pow]; simp
      have hdrop : v.drop (v.length - 2) = [!(TauCeti.thueMorse q'), !(TauCeti.thueMorse q')] := by
        refine List.ext_getElem (by simp; omega) fun j _ hj₂ ↦ ?_
        rcases j with _ | _ | j'
        · simpa [List.getElem_drop] using hv_pen
        · have hidx : v.length - 2 + 1 = v.length - 1 := by omega
          simpa [List.getElem_drop, hidx] using hv_last
        · simp at hj₂
      exact not_isCubefree_clipFactorMorph_of_prefix_or_suffix
        ⟨_, Or.inr (Or.inr (Or.inl (hdrop ▸ List.drop_suffix _ _)))⟩

/-- Negative half of Theorem `t:TMfact3free`: no clipped Thue–Morse morphism of length
`3 * 2 ^ n` is cubefree. -/
theorem not_cubefree_clipTM_three_mul_two_pow (n ℓ : ℕ) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM ℓ (3 * 2 ^ n)) := by
  rw [clipTM_def]
  exact not_isCubefree_clipFactorMorph_of_length_three_mul_two_pow n
    (List.isFactorOfInf_infSlice _ _ _) (List.length_infSlice _ _ _)

private lemma thueMorse_lt_sixteen {r : ℕ} (hr : r < 16) :
    TauCeti.thueMorse r = [false, true, true, false, true, false, false, true,
      true, false, false, true, false, true, true, false][r]'(by simpa using hr) := by
  have h := congrArg (·[r]?) ThueMorse.infPrefix_thueMorse_sixteen
  simpa [List.getElem?_infPrefix, hr] using h

private lemma infSlice_four_eq (f : ℕ → Bool) (s : ℕ) :
    List.infSlice f s 4 = [f s, f (s + 1), f (s + 2), f (s + 3)] := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rcases j with _ | _ | _ | _ | j' <;> [rfl; rfl; rfl; rfl; (simp at hj; omega)]

private lemma infSlice_thueMorse_four_prefix (s k : ℕ) (hk : 4 ≤ k) :
    List.infSlice TauCeti.thueMorse s 4 <+: List.infSlice TauCeti.thueMorse s k := by
  refine ⟨List.infSlice TauCeti.thueMorse (s + 4) (k - 4),
    List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_⟩
  by_cases hj4 : j < 4
  · rw [List.getElem_append_left (by simp [hj4])]; simp [List.getElem_infSlice]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_infSlice, List.getElem_infSlice]; congr 1; omega

private lemma infSlice_thueMorse_four_suffix (s k : ℕ) (hk : 4 ≤ k) :
    List.infSlice TauCeti.thueMorse (s + k - 4) 4 <:+ List.infSlice TauCeti.thueMorse s k := by
  refine ⟨List.infSlice TauCeti.thueMorse s (k - 4),
    List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_⟩
  by_cases hjk : j < k - 4
  · rw [List.getElem_append_left (by simp [hjk])]; simp [List.getElem_infSlice]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_infSlice, List.getElem_infSlice]; congr 1; omega

private lemma tm_eight (q r : ℕ) (hr : r < 8) :
    TauCeti.thueMorse (8 * q + r) = xor (TauCeti.thueMorse q) (TauCeti.thueMorse r) := by
  rw [show 8 * q + r = q * 2 ^ 3 + r by omega]; exact ThueMorse.thueMorse_mul_two_pow_add hr

private lemma infSlice_thueMorse_eight_add_one (q : ℕ) :
    List.infSlice TauCeti.thueMorse (8 * q + 1) 4 =
      if TauCeti.thueMorse q then [false, false, true, false] else [true, true, false, true] := by
  rw [infSlice_four_eq, show 8 * q + 1 + 1 = 8 * q + 2 by omega,
    show 8 * q + 1 + 2 = 8 * q + 3 by omega, show 8 * q + 1 + 3 = 8 * q + 4 by omega,
    tm_eight q 1 (by decide), tm_eight q 2 (by decide), tm_eight q 3 (by decide),
    tm_eight q 4 (by decide), thueMorse_lt_sixteen (by decide : 1 < 16),
    thueMorse_lt_sixteen (by decide : 2 < 16), thueMorse_lt_sixteen (by decide : 3 < 16),
    thueMorse_lt_sixteen (by decide : 4 < 16)]
  cases TauCeti.thueMorse q <;> rfl

private lemma infSlice_thueMorse_eight_add_five (q : ℕ) :
    List.infSlice TauCeti.thueMorse (8 * q + 5) 4 =
      [TauCeti.thueMorse q, TauCeti.thueMorse q, !(TauCeti.thueMorse q),
        TauCeti.thueMorse (q + 1)] := by
  rw [infSlice_four_eq, show 8 * q + 5 + 1 = 8 * q + 6 by omega,
    show 8 * q + 5 + 2 = 8 * q + 7 by omega, show 8 * q + 5 + 3 = 8 * (q + 1) + 0 by omega,
    tm_eight q 5 (by decide), tm_eight q 6 (by decide), tm_eight q 7 (by decide),
    tm_eight (q + 1) 0 (by decide), thueMorse_lt_sixteen (by decide : 5 < 16),
    thueMorse_lt_sixteen (by decide : 6 < 16), thueMorse_lt_sixteen (by decide : 7 < 16),
    thueMorse_lt_sixteen (by decide : 0 < 16)]
  simp

private lemma infSlice_thueMorse_eight_add_six (q : ℕ) :
    List.infSlice TauCeti.thueMorse (8 * q + 6) 4 =
      [TauCeti.thueMorse q, !(TauCeti.thueMorse q),
        TauCeti.thueMorse (q + 1), !(TauCeti.thueMorse (q + 1))] := by
  rw [infSlice_four_eq, show 8 * q + 6 + 1 = 8 * q + 7 by omega,
    show 8 * q + 6 + 2 = 8 * (q + 1) + 0 by omega, show 8 * q + 6 + 3 = 8 * (q + 1) + 1 by omega,
    tm_eight q 6 (by decide), tm_eight q 7 (by decide), tm_eight (q + 1) 0 (by decide),
    tm_eight (q + 1) 1 (by decide), thueMorse_lt_sixteen (by decide : 6 < 16),
    thueMorse_lt_sixteen (by decide : 7 < 16), thueMorse_lt_sixteen (by decide : 0 < 16),
    thueMorse_lt_sixteen (by decide : 1 < 16)]
  simp

private lemma infSlice_thueMorse_eight_add_seven (q : ℕ) :
    List.infSlice TauCeti.thueMorse (8 * q + 7) 4 =
      [!(TauCeti.thueMorse q), TauCeti.thueMorse (q + 1),
        !(TauCeti.thueMorse (q + 1)), !(TauCeti.thueMorse (q + 1))] := by
  rw [infSlice_four_eq, show 8 * q + 7 + 1 = 8 * (q + 1) + 0 by omega,
    show 8 * q + 7 + 2 = 8 * (q + 1) + 1 by omega,
    show 8 * q + 7 + 3 = 8 * (q + 1) + 2 by omega,
    tm_eight q 7 (by decide), tm_eight (q + 1) 0 (by decide), tm_eight (q + 1) 1 (by decide),
    tm_eight (q + 1) 2 (by decide), thueMorse_lt_sixteen (by decide : 7 < 16),
    thueMorse_lt_sixteen (by decide : 0 < 16), thueMorse_lt_sixteen (by decide : 1 < 16),
    thueMorse_lt_sixteen (by decide : 2 < 16)]
  simp

private lemma infSlice_thueMorse_le_sixteen_four {s : ℕ} (hs : s + 4 ≤ 16) :
    List.infSlice TauCeti.thueMorse s 4 =
      ([false, true, true, false, true, false, false, true,
        true, false, false, true, false, true, true, false].drop s).take 4 := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ _ ↦ ?_
  have hj4 : j < 4 := by simpa using hj₁
  simp [List.getElem_infSlice, thueMorse_lt_sixteen (by omega : s + j < 16)]

private lemma hasClippedCubefreeShape_of_four_prefix {s m q : ℕ} (hm4 : 4 ≤ m)
    (hpre_eq : List.infSlice TauCeti.thueMorse s 4 = [false, true, true, false] ∨
      List.infSlice TauCeti.thueMorse s 4 = [true, false, false, true])
    (hsuf_eq : s + m - 4 = 8 * q + 1) :
    HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse s m) := by
  have hpre := infSlice_thueMorse_four_prefix s m hm4
  have hp := hpre_eq.imp (· ▸ hpre) (· ▸ hpre)
  have h4s := infSlice_thueMorse_four_suffix s m hm4
  rw [hsuf_eq, infSlice_thueMorse_eight_add_one q] at h4s
  have hs : [false, false, true, false] <:+ List.infSlice TauCeti.thueMorse s m ∨
      [true, true, false, true] <:+ List.infSlice TauCeti.thueMorse s m := by
    cases hq0 : TauCeti.thueMorse q
    · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at h4s; exact Or.inr h4s
    · simp only [hq0, ↓reduceIte] at h4s; exact Or.inl h4s
  exact hasClippedCubefreeShape_iff.mpr (Or.inl ⟨hp, hs⟩)

private lemma hasClippedCubefreeShape_mod_eight_eq_one {m : ℕ} (hm1 : m % 8 = 1) (hm9 : 9 ≤ m) :
    HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse 4 m) :=
  hasClippedCubefreeShape_of_four_prefix (by omega)
    (Or.inr (by rw [infSlice_thueMorse_le_sixteen_four (by decide)]; decide))
    (by omega : 4 + m - 4 = 8 * (m / 8) + 1)

private lemma hasClippedCubefreeShape_mod_eight_eq_five {m : ℕ} (hm5 : m % 8 = 5) :
    HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse 0 m) :=
  hasClippedCubefreeShape_of_four_prefix (by omega)
    (Or.inl (by rw [infSlice_thueMorse_le_sixteen_four (by decide)]; decide))
    (by omega : 0 + m - 4 = 8 * (m / 8) + 1)

private lemma hasClippedCubefreeShape_mod_eight_eq_seven {m : ℕ} (hm7 : m % 8 = 7) :
    HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse 6 m) :=
  hasClippedCubefreeShape_of_four_prefix (by omega)
    (Or.inl (by rw [infSlice_thueMorse_le_sixteen_four (by decide)]; decide))
    (by omega : 6 + m - 4 = 8 * (m / 8 + 1) + 1)

private lemma hasClippedCubefreeShape_mod_eight_eq_three {m : ℕ} (hm3 : m % 8 = 3) (hne : m ≠ 3) :
    HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse (m - 5) m) ∨
      HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse (m - 4) m) := by
  set q₀ := m / 8 - 1; have hm_eq : m = 8 * (q₀ + 1) + 3 := by omega
  have h2q1 := TauCeti.thueMorse_two_mul_add_one q₀
  have h2q2 : TauCeti.thueMorse (2 * q₀ + 1 + 1) = TauCeti.thueMorse (q₀ + 1) := by
    rw [show 2 * q₀ + 1 + 1 = 2 * (q₀ + 1) by omega, TauCeti.thueMorse_two_mul]
  by_cases htm : TauCeti.thueMorse (q₀ + 1) = !(TauCeti.thueMorse q₀)
  · left
    have hpre_val : List.infSlice TauCeti.thueMorse (m - 5) 4 =
        [TauCeti.thueMorse q₀, !(TauCeti.thueMorse q₀),
          !(TauCeti.thueMorse q₀), TauCeti.thueMorse q₀] := by
      rw [show m - 5 = 8 * q₀ + 6 by omega, infSlice_thueMorse_eight_add_six, htm, Bool.not_not]
    have hsuf_val : List.infSlice TauCeti.thueMorse (m - 5 + m - 4) 4 =
        [!(TauCeti.thueMorse q₀), !(TauCeti.thueMorse q₀),
          TauCeti.thueMorse q₀, !(TauCeti.thueMorse q₀)] := by
      rw [show m - 5 + m - 4 = 8 * (2 * q₀ + 1) + 5 by omega,
        infSlice_thueMorse_eight_add_five, h2q1, h2q2, htm, Bool.not_not]
    have hpre := hpre_val ▸ infSlice_thueMorse_four_prefix (m - 5) m (by omega)
    have hsuf := hsuf_val ▸ infSlice_thueMorse_four_suffix (m - 5) m (by omega)
    rw [hasClippedCubefreeShape_iff]; left
    cases ha : TauCeti.thueMorse q₀ <;> simp only [ha, Bool.not_false, Bool.not_true] at hpre hsuf
    · exact ⟨Or.inl hpre, Or.inr hsuf⟩
    · exact ⟨Or.inr hpre, Or.inl hsuf⟩
  · right
    have htm_eq : TauCeti.thueMorse (q₀ + 1) = TauCeti.thueMorse q₀ := by
      cases h1 : TauCeti.thueMorse q₀ <;> cases h2 : TauCeti.thueMorse (q₀ + 1) <;>
        first | rfl | exact absurd (by simp [h1, h2]) htm
    have hpre_val : List.infSlice TauCeti.thueMorse (m - 4) 4 =
        [!(TauCeti.thueMorse q₀), TauCeti.thueMorse q₀,
          !(TauCeti.thueMorse q₀), !(TauCeti.thueMorse q₀)] := by
      rw [show m - 4 = 8 * q₀ + 7 by omega, infSlice_thueMorse_eight_add_seven, htm_eq]
    have hsuf_val : List.infSlice TauCeti.thueMorse (m - 4 + m - 4) 4 =
        [!(TauCeti.thueMorse q₀), TauCeti.thueMorse q₀,
          TauCeti.thueMorse q₀, !(TauCeti.thueMorse q₀)] := by
      rw [show m - 4 + m - 4 = 8 * (2 * q₀ + 1) + 6 by omega,
        infSlice_thueMorse_eight_add_six, h2q1, h2q2, htm_eq, Bool.not_not]
    have hpre := hpre_val ▸ infSlice_thueMorse_four_prefix (m - 4) m (by omega)
    have hsuf := hsuf_val ▸ infSlice_thueMorse_four_suffix (m - 4) m (by omega)
    rw [hasClippedCubefreeShape_iff]; right
    cases ha : TauCeti.thueMorse q₀ <;> simp only [ha, Bool.not_false, Bool.not_true] at hpre hsuf
    · exact ⟨Or.inr hpre, Or.inr hsuf⟩
    · exact ⟨Or.inl hpre, Or.inl hsuf⟩

private lemma isCubefree_clipTM_lift {ℓ m n : ℕ}
    (h : IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM ℓ m)) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM (ℓ * 2 ^ n) (m * 2 ^ n)) := by
  rw [clipTM_def, infSlice_thueMorse_mul_two_pow_mul, clipFactorMorph_tmMorph_pow_expand]
  have htm3 : IsExtPowerFreeMorphism (ExtReal.ofReal 3) tmMorph :=
    tmMorph_extPowerFree (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
  exact (htm3.pow n).comp (by simpa [clipTM_def] using h)

/-- Theorem `t:TMfact3free` (a): if `m % 8 = 1`, then `clipTM (4 * 2 ^ n) (m * 2 ^ n)` is cubefree.
-/
theorem isCubefree_clipTM_mod_eight_eq_one {m : ℕ} (hm1 : m % 8 = 1) (n : ℕ) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM (4 * 2 ^ n) (m * 2 ^ n)) := by
  rcases eq_or_ne m 1 with rfl | hne
  · have htm4 : TauCeti.thueMorse 4 = true := by rw [thueMorse_lt_sixteen (by decide)]; rfl
    rw [one_mul, clipTM_def, infSlice_thueMorse_mul_two_pow, htm4]
    have hcomp : clipFactorMorph ((tmMorph.pow n).mapLetter true) =
        (tmMorph.pow n).comp thetaMorph := by
      apply WordMorphism.ext; funext b; cases b
      · simp [WordMorphism.comp_mapLetter]
      · simpa [WordMorphism.comp_mapLetter] using (tmMorph_pow_mapLetter_not n true).symm
    rw [hcomp]
    have htm3 : IsExtPowerFreeMorphism (ExtReal.ofReal 3) tmMorph :=
      tmMorph_extPowerFree (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
    exact (htm3.pow n).comp (isExtPowerFreeMorphism_thetaMorph _)
  · refine isCubefree_clipTM_lift (by
      rw [clipTM_def]
      exact isCubefree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _)
        (hasClippedCubefreeShape_mod_eight_eq_one hm1 (by omega)))

/-- Theorem `t:TMfact3free` (b), repaired for arbitrary `n`: if `m % 8 = 3` and `m ≠ 3`, then
either `clipTM ((m - 5) * 2 ^ n) (m * 2 ^ n)` or `clipTM ((m - 4) * 2 ^ n) (m * 2 ^ n)` is
cubefree. -/
theorem isCubefree_clipTM_mod_eight_eq_three {m : ℕ} (hm3 : m % 8 = 3) (hne : m ≠ 3) (n : ℕ) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM ((m - 5) * 2 ^ n) (m * 2 ^ n)) ∨
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM ((m - 4) * 2 ^ n) (m * 2 ^ n)) := by
  rcases hasClippedCubefreeShape_mod_eight_eq_three hm3 hne with h5 | h4
  · left; exact isCubefree_clipTM_lift (by
      rw [clipTM_def]; exact isCubefree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _) h5)
  · right; exact isCubefree_clipTM_lift (by
      rw [clipTM_def]; exact isCubefree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _) h4)

/-- Theorem `t:TMfact3free` (b) at `n = 0`: if `k % 8 = 3` and `k ≠ 3`, then either
`clipTM (k - 5) k` or `clipTM (k - 4) k` is cubefree. -/
theorem isCubefree_clipTM_mod_eight_eq_three_zero {k : ℕ} (hk3 : k % 8 = 3) (hne : k ≠ 3) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM (k - 5) k) ∨
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM (k - 4) k) := by
  simpa using isCubefree_clipTM_mod_eight_eq_three hk3 hne 0

/-- Counterexample witness to the unshifted `f_{k-5, k} ∨ f_{k-4, k}` phrasing of Theorem
`t:TMfact3free` (b) at `m = 11, n = 1, k = 22`: neither `clipTM 17 22` nor `clipTM 18 22` is
cubefree. -/
theorem not_cubefree_clipTM_twenty_two_shift_erratum :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM 17 22) ∧
      ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM 18 22) := by
  have h16 : ∀ r, r < 16 → TauCeti.thueMorse (16 + r) = !(TauCeti.thueMorse r) := fun r hr ↦ by
    rw [show 16 + r = 1 * 2 ^ 4 + r by omega,
      ThueMorse.thueMorse_mul_two_pow_add hr, TauCeti.thueMorse_one]; simp
  have h17_4 : List.infSlice TauCeti.thueMorse 17 4 = [false, false, true, false] := by
    rw [infSlice_four_eq, show (17 : ℕ) + 3 = 16 + 4 by decide,
      show (17 : ℕ) + 2 = 16 + 3 by decide, show (17 : ℕ) + 1 = 16 + 2 by decide,
      show (17 : ℕ) = 16 + 1 by decide,
      h16 1 (by decide), h16 2 (by decide), h16 3 (by decide), h16 4 (by decide),
      thueMorse_lt_sixteen (by decide : 1 < 16), thueMorse_lt_sixteen (by decide : 2 < 16),
      thueMorse_lt_sixteen (by decide : 3 < 16), thueMorse_lt_sixteen (by decide : 4 < 16)]
    rfl
  have h18_4 : List.infSlice TauCeti.thueMorse 18 4 = [false, true, false, true] := by
    rw [infSlice_four_eq, show (18 : ℕ) + 3 = 16 + 5 by decide,
      show (18 : ℕ) + 2 = 16 + 4 by decide, show (18 : ℕ) + 1 = 16 + 3 by decide,
      show (18 : ℕ) = 16 + 2 by decide,
      h16 2 (by decide), h16 3 (by decide), h16 4 (by decide), h16 5 (by decide),
      thueMorse_lt_sixteen (by decide : 2 < 16), thueMorse_lt_sixteen (by decide : 3 < 16),
      thueMorse_lt_sixteen (by decide : 4 < 16), thueMorse_lt_sixteen (by decide : 5 < 16)]
    rfl
  have h17 : [false, false] <+: List.infSlice TauCeti.thueMorse 17 22 :=
    (by decide : [false, false] <+: [false, false, true, false]).trans
      (h17_4 ▸ infSlice_thueMorse_four_prefix 17 22 (by omega))
  have h18 : [false, true, false, true] <+: List.infSlice TauCeti.thueMorse 18 22 :=
    h18_4 ▸ infSlice_thueMorse_four_prefix 18 22 (by omega)
  exact ⟨by rw [clipTM_def]
            exact not_isCubefree_clipFactorMorph_of_prefix_or_suffix ⟨false, Or.inl h17⟩,
    by rw [clipTM_def]
       exact not_isCubefree_clipFactorMorph_of_prefix_or_suffix ⟨false, Or.inr (Or.inl h18)⟩⟩

/-- Theorem `t:TMfact3free` (c): if `m % 8 = 5`, then `clipTM 0 (m * 2 ^ n)` is cubefree. -/
theorem isCubefree_clipTM_mod_eight_eq_five {m : ℕ} (hm5 : m % 8 = 5) (n : ℕ) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM 0 (m * 2 ^ n)) := by
  simpa using isCubefree_clipTM_lift (ℓ := 0) (m := m) (n := n) (by
    rw [clipTM_def]
    exact isCubefree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _)
      (hasClippedCubefreeShape_mod_eight_eq_five hm5))

/-- Theorem `t:TMfact3free` (d): if `m % 8 = 7`, then `clipTM (6 * 2 ^ n) (m * 2 ^ n)` is
cubefree. -/
theorem isCubefree_clipTM_mod_eight_eq_seven {m : ℕ} (hm7 : m % 8 = 7) (n : ℕ) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM (6 * 2 ^ n) (m * 2 ^ n)) := by
  refine isCubefree_clipTM_lift ?_
  rw [clipTM_def]
  exact isCubefree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _)
    (hasClippedCubefreeShape_mod_eight_eq_seven hm7)

/-- Theorem `t:TMfact3free`: for `k = m * 2 ^ n` with `Odd m`, there exists `ℓ` such that
`clipTM ℓ k` is cubefree if and only if `m ≠ 3`. -/
theorem exists_cubefree_clipTM_iff {k m n : ℕ} (hk : k = m * 2 ^ n) (hm : Odd m) :
    (∃ ℓ : ℕ, IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipTM ℓ k)) ↔ m ≠ 3 := by
  subst hk
  constructor
  · rintro ⟨ℓ, hℓ⟩ rfl; exact not_cubefree_clipTM_three_mul_two_pow n ℓ hℓ
  · intro hne; have hmod := Nat.odd_iff.mp hm
    rcases (by omega : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) with h1 | h3 | h5 | h7
    · exact ⟨4 * 2 ^ n, isCubefree_clipTM_mod_eight_eq_one h1 n⟩
    · rcases isCubefree_clipTM_mod_eight_eq_three h3 hne n with h_5 | h_4
      · exact ⟨(m - 5) * 2 ^ n, h_5⟩
      · exact ⟨(m - 4) * 2 ^ n, h_4⟩
    · exact ⟨0, isCubefree_clipTM_mod_eight_eq_five h5 n⟩
    · exact ⟨6 * 2 ^ n, isCubefree_clipTM_mod_eight_eq_seven h7 n⟩

/-- Section 2.3 odd-length clipped Thue–Morse construction: for every odd `m ≥ 5`, there exists `ℓ`
such that `List.infSlice TauCeti.thueMorse ℓ m` satisfies `HasClippedCubefreeShape` and hence
`clipTM ℓ m` is `(3 - 1 / m)⁺`-free. -/
theorem exists_almostThreeFree_odd_clipTM {m : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) :
    ∃ ℓ : ℕ, HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse ℓ m) ∧
      IsExtPowerFreeMorphism (ExtReal.plus (3 - 1 / (m : ℝ))) (clipTM ℓ m) := by
  have hmod := Nat.odd_iff.mp hm
  have hwrap : ∀ ℓ, HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse ℓ m) →
      ∃ ℓ' : ℕ, HasClippedCubefreeShape (List.infSlice TauCeti.thueMorse ℓ' m) ∧
        IsExtPowerFreeMorphism (ExtReal.plus (3 - 1 / (m : ℝ))) (clipTM ℓ' m) := by
    intro ℓ hshape; refine ⟨ℓ, hshape, ?_⟩; rw [clipTM_def]
    simpa [List.length_infSlice] using
      isAlmostThreeFree_clipFactorMorph (List.isFactorOfInf_infSlice _ _ _) hshape
  rcases (by omega : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) with h1 | h3 | h5 | h7
  · exact hwrap 4 (hasClippedCubefreeShape_mod_eight_eq_one h1 (by omega))
  · rcases hasClippedCubefreeShape_mod_eight_eq_three h3 (by omega) with hs5 | hs4
    · exact hwrap (m - 5) hs5
    · exact hwrap (m - 4) hs4
  · exact hwrap 0 (hasClippedCubefreeShape_mod_eight_eq_five h5)
  · exact hwrap 6 (hasClippedCubefreeShape_mod_eight_eq_seven h7)

end TheoremTMFact3Free

/-! ### 2. Theorems `t:comp3free` and `t:3free_lengths` (First Proof) -/

section TheoremComp3Free

private lemma eq_clipFactorMorph_of_isComplementary {h : WordMorphism Bool}
    (hc : IsComplementary h) : h = clipFactorMorph (h.mapLetter false) := by
  apply WordMorphism.ext; funext b; rw [isComplementary_iff] at hc
  cases b <;> simp [hc]

/-- No `3`-uniform complementary binary morphism is cubefree. -/
theorem no_cubefree_complementary_three (h : WordMorphism Bool)
    (hunif : IsUniformMorphism 3 h) (hc : IsComplementary h) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  rw [eq_clipFactorMorph_of_isComplementary hc]
  exact not_isCubefree_clipFactorMorph_length_three_or_six (Or.inl rfl) (hunif false)

/-- No `6`-uniform complementary binary morphism is cubefree. -/
theorem no_cubefree_complementary_six (h : WordMorphism Bool)
    (hunif : IsUniformMorphism 6 h) (hc : IsComplementary h) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  rw [eq_clipFactorMorph_of_isComplementary hc]
  exact not_isCubefree_clipFactorMorph_length_three_or_six (Or.inr rfl) (hunif false)

private lemma exists_odd_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ m n : ℕ, Odd m ∧ k = m * 2 ^ n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hodd : k % 2 = 1
    · exact ⟨k, 0, Nat.odd_iff.mpr hodd, by simp⟩
    · obtain ⟨m, n, hm, heq⟩ := ih (k / 2) (by omega) (by omega)
      have hk2 : k = 2 * (k / 2) := by omega
      exact ⟨m, n + 1, hm, by rw [hk2, heq, pow_succ]; ring⟩

/-- Theorem `t:comp3free`: for `k ≥ 1`, a `k`-uniform cubefree complementary binary morphism exists
if and only if `k ≠ 3` and `k ≠ 6`. -/
theorem exists_cubefree_complementary_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ h : WordMorphism Bool, IsUniformMorphism k h ∧ IsComplementary h ∧
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) h) ↔ k ≠ 3 ∧ k ≠ 6 := by
  constructor
  · rintro ⟨h, hunif, hc, hfree⟩
    exact ⟨fun h3 ↦ no_cubefree_complementary_three h (h3 ▸ hunif) hc hfree,
      fun h6 ↦ no_cubefree_complementary_six h (h6 ▸ hunif) hc hfree⟩
  · rintro ⟨hne3, hne6⟩
    obtain ⟨m, n, hm, hkm⟩ := exists_odd_mul_two_pow hk
    by_cases hm3 : m = 3
    · subst hm3
      have hn2 : 2 ≤ n := by
        by_contra hn_lt
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact hne3 (by simpa using hkm)
        · exact hne6 (by simpa using hkm)
      refine ⟨gMorph.comp (tmMorph.pow (n - 2)), ?_, ?_, ?_⟩
      · have hk_eq : k = 12 * 2 ^ (n - 2) := by
          conv_lhs => rw [hkm, show n = 2 + (n - 2) by omega, pow_add]
          ring
        rw [hk_eq]
        exact isUniformMorphism_comp isUniformMorphism_gMorph
          (isUniformMorphism_tmMorph_pow (n - 2))
      · exact isComplementary_comp isComplementary_gMorph (isComplementary_tmMorph_pow (n - 2))
      · have htm3 : IsExtPowerFreeMorphism (ExtReal.ofReal 3) tmMorph :=
          tmMorph_extPowerFree (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
        exact isCubefree_gMorph.comp (htm3.pow (n - 2))
    · obtain ⟨ℓ, hfree⟩ := (exists_cubefree_clipTM_iff hkm hm).mpr hm3
      refine ⟨clipTM ℓ k, ?_, ?_, hfree⟩
      · simp [clipTM_def, List.length_infSlice]
      · rw [clipTM_def]; exact isComplementary_clipFactorMorph _

/-- Theorem `t:3free_lengths` (first proof): for every `k ≥ 1`, there exists a `k`-uniform cubefree
binary morphism. -/
theorem exists_cubefree_uniform_binary {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : WordMorphism Bool, IsUniformMorphism k h ∧
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  by_cases h3 : k = 3
  · subst h3; exact ⟨rhoMorph, isUniformMorphism_rhoMorph, isCubefree_rhoMorph⟩
  · by_cases h6 : k = 6
    · subst h6
      have htm3 : IsExtPowerFreeMorphism (ExtReal.ofReal 3) tmMorph :=
        tmMorph_extPowerFree (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
      exact ⟨rhoMorph.comp tmMorph,
        isUniformMorphism_comp isUniformMorphism_rhoMorph isUniformMorphism_tmMorph,
        isCubefree_rhoMorph.comp htm3⟩
    · obtain ⟨h, hunif, _, hfree⟩ := (exists_cubefree_complementary_iff hk).mpr ⟨h3, h6⟩
      exact ⟨h, hunif, hfree⟩

end TheoremComp3Free

end Papers.arxiv_2310_15064

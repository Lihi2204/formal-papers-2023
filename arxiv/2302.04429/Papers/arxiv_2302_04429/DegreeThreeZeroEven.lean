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

public import Papers.arxiv_2302_04429.DegreeThreeZeroMain

/-!
# Explicit Degree-Three Siegel Series: Theorem 6.3 at $d = 0$ ($e_1 + e_2$ Even)

This module proves Theorem 6.3 at $n = 3$, $d = 0$ when $e_1 + e_2$ is even
(`explicitSiegelSeriesChi_three_even_zero_mul` and `explicitSiegelSeriesChi_three_even_zero`) for
Masahiro Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under
standard Lean axioms, building on `Papers.arxiv_2302_04429.DegreeThreeZeroMain`.

## Main declarations

- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_even_zero_mul`: cleared-denominator
  evaluation of $(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$ for
  $e_1 + e_2$ even.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_even_zero`: explicit Theorem 6.3
  ($n = 3$, $d = 0$, $e_1 + e_2$ even) evaluation.

## Source correspondence

- `main.tex` lines 1491–1498 (Theorem 6.3, $d = 0$, $e_1 + e_2$
  even).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField
open Finset (Icc mem_Icc sum_congr sum_filter mul_sum sum_mul sum_singleton mem_filter
  mem_insert sum_insert prod_singleton prod_pair prod_insert prod_empty sum_empty sum_eq_zero
  Icc_eq_empty Icc_self sum_add_distrib sum_neg_distrib sum_subset sum_eq_single mem_union
  sum_union disjoint_left sum_const_zero singleton_nonempty inf'_singleton filter_true
  sum_pair filter_empty filter_insert)

section DegreeThreeZeroEvenHelpers

section Abbrevs
variable (F : Type*) [Field F] [ValuativeRel F]
private noncomputable abbrev qC : ℂ := (Nat.card 𝓀[F] : ℂ)
private noncomputable abbrev Hq : ℂ := qC F ^ (1 / 2 : ℂ)
private noncomputable abbrev Xq (s : ℂ) : ℂ := qC F ^ (-s)
private noncomputable abbrev fH : ℂ := 1 - Hq F ^ (-2 : ℤ)
section SE
variable (s : ℂ) (e : Fin 3 → ℤ)
private noncomputable abbrev sS : ℂ := s11 (Xq F s) (Hq F) (e 0)
private noncomputable abbrev sL2 : ℂ := sLo (Xq F s ^ (-2 : ℤ)) (e 0) (e 1)
private noncomputable abbrev sLM : ℂ := sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1)
private noncomputable abbrev sLP : ℂ := sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1)
private noncomputable abbrev sT : ℂ := sTri (Xq F s) (Hq F) (e 0) (e 1)
end SE
end Abbrevs

section UnitsAbbrev
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
private noncomputable abbrev cN : ℂ := chiNegOne h2u ϖ
private noncomputable abbrev aU (i : Fin 3) : ℂ := chiUnit h2u ϖ (α i)
private noncomputable abbrev K0 (e : Fin 3 → ℤ) : ℂ := cN h2u ϖ ^ e 0 * aU h2u ϖ α 0
private noncomputable abbrev uT (e : Fin 3 → ℤ) (s : ℂ) : ℂ := uTail h2u ϖ α e (Xq F s) (Hq F)
end UnitsAbbrev

private abbrev S012 : Finset (Fin 3) := {0, 1, 2}
private abbrev S12 : Finset (Fin 3) := {1, 2}
private abbrev S02 : Finset (Fin 3) := {0, 2}
private abbrev S01 : Finset (Fin 3) := {0, 1}
private abbrev S0 : Finset (Fin 3) := {0}
private abbrev S1 : Finset (Fin 3) := {1}
private abbrev S2 : Finset (Fin 3) := {2}
private abbrev sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev sw02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

section FBase
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma q0 : qC F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
private lemma xq0 (s : ℂ) : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl q0)
private lemma hq0 : Hq F ≠ 0 := cpow_half_ne_zero q0
end FBase

private lemma cpow_part_factor {q : ℂ} (hq : q ≠ 0) (nu : ℤ) (tc : ℕ) (rho : ℤ) (s : ℂ) :
    q ^ ((1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) + (rho : ℂ) / 2) =
      (q ^ (-s)) ^ (-(nu * (tc : ℤ))) * (q ^ (1 / 2 : ℂ)) ^ (nu * (tc : ℤ) * (3 - (tc : ℤ)) +
        rho) := by
  rw [show (1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) + (rho : ℂ) / 2 =
      ((nu * (tc : ℤ) : ℤ) : ℂ) * s + ((nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho : ℤ) : ℂ) / 2 by
      push_cast; ring, cpow_linear_eq_neg_mul_half hq]
private lemma q_inv_eq_H_neg_two (q : ℂ) : q⁻¹ = (q ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_neg_one, ← zpow_mul]; norm_num
private lemma q_neg_zpow (q : ℂ) (k : ℤ) : q ^ (-k) = (q ^ (1 / 2 : ℂ)) ^ (-2 * k) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_mul]; congr 1; ring
private lemma zpow_sq_eq {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Even (a - b)) : x ^ a = x ^ b :=
  by rw [show a = b + (a - b) by ring, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_even_eq_one hx h, mul_one]
private lemma zpow_sq_mul {x : ℂ} (hx : x ^ 2 = 1) (b : ℤ) {a : ℤ} (h : Even (a + 1 - b)) :
    x ^ a * x = x ^ b := by rw [← zpow_add_one₀ (ne_zero_of_sq_eq_one hx)]; exact zpow_sq_eq hx h
private lemma zeq1 {x : ℂ} (hx : x ≠ 0) {a b : ℤ} (c : ℤ) (h : a + b = c := by ring) :
    x ^ a * x ^ b = x ^ c := by rw [← zpow_add₀ hx, h]
private lemma zeq3 {x : ℂ} (hx : x ≠ 0) {a b c : ℤ} (d : ℤ) (h : a + b + c = d := by ring) :
    x ^ a * x ^ b * x ^ c = x ^ d := by rw [← zpow_add₀ hx, ← zpow_add₀ hx, h]
private lemma zs {x : ℂ} (hx : x ≠ 0) (c a b : ℤ) (h : c = a + b := by ring) :
    x ^ c = x ^ a * x ^ b := by rw [h, zpow_add₀ hx]
private lemma zs3 {x : ℂ} (hx : x ≠ 0) (d a b c : ℤ) (h : d = a + b + c := by ring) :
    x ^ d = x ^ a * x ^ b * x ^ c := by rw [h, zpow_add₀ hx, zpow_add₀ hx]
private lemma zsub_add (a b : ℤ) : a - b = a + -b := sub_eq_add_neg a b
private lemma zneg_inv (x : ℂ) (n : ℤ) : x ^ (-n) = x⁻¹ ^ n := by rw [zpow_neg, inv_zpow]
private lemma zpow_mul2_eq {x : ℂ} (k : ℤ) : x ^ (2 * k) = (x ^ k) ^ 2 := by
  rw [mul_comm, zpow_mul]; norm_cast
private lemma zpow_mul3_eq {x : ℂ} (k : ℤ) : x ^ (3 * k) = (x ^ k) ^ 3 := by
  rw [mul_comm, zpow_mul]; norm_cast
private lemma icc_cons1 {a b : ℤ} (_ : a - 1 ≤ b) (f : ℤ → ℂ) : ∑ k ∈ Icc (a - 1) b, f k =
    f (a - 1) + ∑ k ∈ Icc a b, f k := by rw [show Icc (a - 1) b = insert (a - 1) (Icc a b) by
  ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp [mem_Icc])]
private lemma icc_snoc {a b : ℤ} (_ : a ≤ b) (f : ℤ → ℂ) : ∑ k ∈ Icc a b, f k =
    f b + ∑ k ∈ Icc a (b - 1), f k := by rw [show Icc a b = insert b (Icc a (b - 1)) by
  ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp [mem_Icc])]
private lemma icc_split1 {a b c : ℤ} (_ : a ≤ b) (_ : b - 1 ≤ c) (f : ℤ → ℂ) : ∑ k ∈ Icc a c, f k =
    ∑ k ∈ Icc a (b - 1), f k + ∑ k ∈ Icc b c, f k := by rw [show Icc a c = Icc a (b - 1) ∪ Icc b c
  by ext k; simp only [mem_Icc, mem_union]; omega, sum_union (disjoint_left.mpr fun _ h₁ h₂ ↦ by
  rw [mem_Icc] at h₁ h₂; omega)]
private lemma sum_Icc_cut_tri {a b c : ℤ} (hc : c ≤ -2) (f : ℤ → ℤ → ℂ) :
    ∑ l₀ ∈ Icc a (-3), ∑ l₁ ∈ Icc (max b (l₀ + 1)) c, f l₀ l₁ =
      ∑ l₀ ∈ Icc a c, ∑ l₁ ∈ Icc (max b (l₀ + 1)) c, f l₀ l₁ := by
  by_cases hc3 : c ≤ -3
  · refine (sum_subset (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans hc3⟩)
      fun x h1 h2 ↦ by rw [mem_Icc] at h1 h2; rw [Icc_eq_empty (by omega), sum_empty]).symm
  · rw [show c = -2 by omega]; exact sum_subset (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp hx).1, by
      have := (mem_Icc.mp hx).2; omega⟩) fun x h1 h2 ↦ by
      rw [mem_Icc] at h1 h2; rw [Icc_eq_empty (by omega), sum_empty]
private lemma sum_tri_split_le {a b c : ℤ} (_ : b ≤ c) (g : ℤ → ℤ → ℂ) :
    ∑ l₀ ∈ Icc a b, ∑ l₁ ∈ Icc (max b (l₀ + 1)) c, g l₀ l₁ =
      (∑ l₀ ∈ Icc a (b - 1), g l₀ b) + ∑ l₀ ∈ Icc a b, ∑ l₁ ∈ Icc (b + 1) c, g l₀ l₁ := by
  have hstep : ∑ l₀ ∈ Icc a b, ∑ l₁ ∈ Icc (max b (l₀ + 1)) c, g l₀ l₁ = ∑ l₀ ∈ Icc a b,
      ((if l₀ ≤ b - 1 then g l₀ b else 0) + ∑ l₁ ∈ Icc (b + 1) c, g l₀ l₁) := by
    refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
    by_cases hle : l₀ ≤ b - 1
    · rw [show max b (l₀ + 1) = b by omega, show Icc b c = insert b (Icc (b + 1) c) by
        ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp [mem_Icc]),
        ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    · rw [show max b (l₀ + 1) = b + 1 by omega, ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        zero_add]
  rw [hstep, sum_add_distrib, ← sum_filter, show (Icc a b).filter (· ≤ b - 1) = Icc a (b - 1) by
    ext k; simp only [mem_filter, mem_Icc]; omega]
private lemma sum_Icc_eq_sLo_even {r : ℂ} (hr0 : r ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hev : Even (e0 + e1)) : ∑ k ∈ Icc (-e1) (-e0 - 2), r ^ k = r ^ (-e1) + (1 + r) * sLo r e0 e1
    := by
  have hcs (S : Finset ℤ) : ContinuousAt (fun x : ℂ ↦ ∑ k ∈ S, x ^ k) r := by
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]; exact (continuousAt_zpow₀ r a (Or.inl hr0)).tendsto.add ih
  simp_rw [sLo_def]; refine eq_of_punctured_eq (S := ({0, 1} : Set ℂ)) (by simp) (hcs _)
    ((continuousAt_zpow₀ _ (-e1) (Or.inl hr0)).tendsto.add
      ((tendsto_const_nhds.add continuousAt_id).mul (hcs _))) fun x hx ↦ ?_
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx (Or.inr (sub_eq_zero.mp h).symm)
  dsimp only [id_eq]; apply mul_left_cancel₀ hx1; rw [mul_zpow_sum_Icc hx0 (by omega), mul_add,
    ← sLo_def, ← mul_assoc, show (1 - x) * (1 + x) = 1 - x ^ 2 by ring, mul_sLo_of_lt hx0 hlt,
    ite_eq_left_iff.mpr fun h ↦ absurd hev h, show -e0 - 2 + 1 = -e0 - 1 by ring,
    zpow_add_one₀ hx0]; ring
private lemma sum_Icc_neg_e0_sub_one {e0 : ℤ} (he0 : 0 ≤ e0) (f : ℤ → ℂ)
    (hf : ∀ l, -e0 ≤ l → f l = 0) : ∑ l ∈ Icc (-(e0 + 1)) (-1), f l = f (-e0 - 1) := by
  rw [show -(e0 + 1) = -e0 - 1 by ring]; exact sum_eq_single (-e0 - 1) (fun l hl _ ↦ hf l
    (by rw [mem_Icc] at hl; omega)) fun h ↦ (h (mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
private lemma sum_Icc_eq_neg_e0_sub_one {e0 : ℤ} (_he0 : 0 ≤ e0) (l₀ : ℤ) (f : ℤ → ℂ)
    (hf : ∀ l₁, -e0 ≤ l₁ → f l₁ = 0) : ∑ l₁ ∈ Icc (max (-e0 - 1) (l₀ + 1)) (-1), f l₁ =
      if l₀ ≤ -e0 - 2 then f (-e0 - 1) else 0 := by
  by_cases hl : l₀ ≤ -e0 - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; exact sum_eq_single (-e0 - 1) (fun x hx _ ↦ hf x
      (by rw [mem_Icc, max_le_iff] at hx; omega)) fun hm ↦ (hm (mem_Icc.mpr ⟨max_le le_rfl
      (by omega), by omega⟩)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    exact sum_eq_zero fun x hx ↦ hf x (by rw [mem_Icc, max_le_iff] at hx; omega)
private lemma blockLowerBound_eq_of_le {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {e : Fin 3 → ℤ} {a : Fin 3} {z : ℤ} (ha : a ∈ S) (h1 : (if a < σ a then e a else e a + 1) ≤ z)
    (h2 : ∀ i ∈ S, z ≤ if i < σ i then e i else e i + 1) : blockLowerBound σ S e = z :=
  (blockLowerBound_of_nonempty _ ⟨a, ha⟩ e).trans <|
    le_antisymm ((Finset.inf'_le _ ha).trans h1) (Finset.le_inf' _ _ h2)
private lemma sLo_mul_even {r d : ℂ} (hr : r ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1) (hev : Even (e0 + e1))
    {lhs rhs : ℂ} (h1 : d * (1 - r ^ 2) = lhs) (h2 : d * (r ^ (-e1 + 1) - r ^ (-e0 - 1)) = rhs) :
    lhs * sLo r e0 e1 = rhs := by
  rw [← h1, mul_assoc, mul_sLo_of_lt hr hlt, ite_eq_left_iff.mpr fun h ↦ absurd hev h, h2]
private lemma sLo2_mul_eq {X : ℂ} (hX : X ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1) (hev : Even (e0 + e1)) :
    (X ^ (-2 : ℤ) - X ^ 2) * sLo (X ^ (-2 : ℤ)) e0 e1 = (X ^ e0) ^ 2 * X ^ 4 - (X ^ e1) ^ 2 :=
  sLo_mul_even (d := -X ^ 2) (zpow_ne_zero (-2) hX) hlt hev
    (by simp only [zpow_neg, zpow_ofNat]; field_simp [hX]; ring)
    (by rw [← zpow_mul, ← zpow_mul, show -2 * (-e1 + 1) = 2 * e1 - 2 by ring, show -2 * (-e0 - 1) =
        2 * e0 + 2 by ring, zpow_sub₀ hX, zpow_add₀ hX, zpow_mul2_eq, zpow_mul2_eq]
        simp only [zpow_ofNat]; field_simp [hX]; ring)
private lemma sLoM_mul_eq {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hev : Even (e0 + e1)) : (1 - X ^ 2 * H ^ 2) * sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) e0 e1 =
      X ^ e0 * X ^ 3 * H ^ e0 * H ^ 3 - X ^ e1 * X * H ^ e1 * H :=
  sLo_mul_even (d := -(X ^ 2 * H ^ 2)) (mul_ne_zero (zpow_ne_zero (-1) hX) (zpow_ne_zero (-1) hH))
    hlt hev (by simp only [zpow_neg_one]; field_simp [hX, hH]; ring)
    (by rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          show -1 * (-e1 + 1) = e1 + (-1 : ℤ) by ring, show -1 * (-e0 - 1) = e0 + 1 by ring,
          zpow_add₀ hX, zpow_add₀ hH, zpow_add_one₀ hX, zpow_add_one₀ hH]
        simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring)
private lemma sLoP_mul_eq {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hev : Even (e0 + e1)) : (1 - X ^ 2 * H ^ (-2 : ℤ)) * sLo (X ^ (-1 : ℤ) * H) e0 e1 =
      X ^ e0 * X ^ 3 * (H ^ e0)⁻¹ * H ^ (-3 : ℤ) - X ^ e1 * X * (H ^ e1)⁻¹ * H⁻¹ :=
  sLo_mul_even (d := -(X ^ 2 * H ^ (-2 : ℤ))) (mul_ne_zero (zpow_ne_zero (-1) hX) hH) hlt hev
    (by simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring)
    (by rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, show -1 * (-e1 + 1) = e1 + (-1 : ℤ) by
          ring, show -1 * (-e0 - 1) = e0 + 1 by ring, zpow_add₀ hX, zpow_add_one₀ hX,
          zpow_add_one₀ hH, zpow_sub_one₀ hH, zpow_neg, zpow_neg]
        simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring)
private lemma cpow_d0_pref_even {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (e0 e1 e2 : ℤ) :
    (q ^ (-2 * s - 1) = X ^ 2 * H ^ (-2 : ℤ) ∧ q ^ (-2 * s + 1) = X ^ 2 * H ^ 2 ∧
      q ^ (-2 * s - 2) = X ^ 2 * H ^ (-4 : ℤ) ∧ q⁻¹ = H ^ (-2 : ℤ)) ∧
    (q ^ (-((e0 : ℂ) + 3) * s - (5 / 2 : ℂ)) = X ^ (e0 + 3) * H ^ (-5 : ℤ) ∧
      q ^ ((e0 : ℂ) + 1) = H ^ (2 * e0 + 2) ∧ q ^ (-((e1 : ℂ) - (e0 : ℂ)) * s +
        ((e1 : ℂ) - (e0 : ℂ)) / 2) = X ^ (e1 - e0) * H ^ (e1 - e0) ∧
      q ^ (-((e2 : ℂ) - (e0 : ℂ)) * s) = X ^ (e2 - e0) ∧ q ^ (((e0 : ℂ) + (e1 : ℂ)) / 2) =
        H ^ (e0 + e1) ∧ q ^ (-((e0 : ℂ) + (e1 : ℂ)) * s) = X ^ (e0 + e1)) := by
  have hE (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2 := by push_cast; ring) :
      q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]
  have hH2 : H ^ (2 : ℤ) = q := by rw [hH]; exact cpow_half_sq_zpow q
  refine ⟨⟨by simpa [zpow_ofNat] using hE (-2) (-2), by simpa [zpow_ofNat] using hE (-2) 2,
      by simpa [zpow_ofNat] using hE (-2) (-4), by rw [zpow_neg, hH2]⟩,
    ⟨by simpa using hE (-(e0 + 3)) (-5), by simpa using hE 0 (2 * e0 + 2),
      by simpa using hE (-(e1 - e0)) (e1 - e0), by simpa using hE (-(e2 - e0)) 0,
      by simpa using hE 0 (e0 + e1), by simpa using hE (-(e0 + e1)) 0⟩⟩
private lemma d0_even_eq_alg {X H c0 R x0 x2 y0 s0 : ℂ} (hH : H ≠ 0) (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (hs0 : (1 - X ^ 2 * H ^ (-2 : ℤ)) * s0 =
      X ^ 2 * H ^ (-2 : ℤ) - x0 ^ 2 * X ^ 2 * y0 ^ (-2 : ℤ) * H ^ (-2 : ℤ)) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) *
        (-(x0 ^ 2 * X ^ 2 * H ^ (-6 : ℤ) * (c0 * R * x2 * X * H⁻¹)) +
          (1 - H ^ (-2 : ℤ)) * y0 ^ 2 * H ^ (-2 : ℤ) * (c0 * R * x2 * X * H⁻¹) * s0) =
      c0 * x0 * X ^ 3 * H ^ (-5 : ℤ) * (R * x2 * x0⁻¹ * (1 - X ^ 2 * H ^ 2) *
        (y0 ^ 2 * (1 - H ^ (-2 : ℤ)) - x0 ^ 2 * (1 - X ^ 2 * H ^ (-4 : ℤ)))) := by
  have h1 := congrArg ((1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * y0 ^ 2 * H ^ (-2 : ℤ) *
    (c0 * R * x2 * X * H⁻¹) * ·) hs0
  suffices h : (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (-(x0 ^ 2 * X ^ 2 * H ^ (-6 : ℤ)
      * (c0 * R * x2 * X * H⁻¹))) + (1 - X ^ 2 * H ^ 2) * (1 - H ^ (-2 : ℤ)) * y0 ^ 2 *
      H ^ (-2 : ℤ) * (c0 * R * x2 * X * H⁻¹) * (X ^ 2 * H ^ (-2 : ℤ) - x0 ^ 2 * X ^ 2 *
      y0 ^ (-2 : ℤ) * H ^ (-2 : ℤ)) = c0 * x0 * X ^ 3 * H ^ (-5 : ℤ) * (R * x2 * x0⁻¹ *
      (1 - X ^ 2 * H ^ 2) * (y0 ^ 2 * (1 - H ^ (-2 : ℤ)) - x0 ^ 2 * (1 - X ^ 2 * H ^ (-4 : ℤ))))
    by linear_combination h1 + h
  simp only [zpow_neg, zpow_ofNat]; field_simp [hH, hx0, hy0]; ring
private lemma d0_even_lt_alg {X H c0 a0 R x0 x1 x2 y0 y1 s0 s2 sm sp st : ℂ} (hX : X ≠ 0)
    (hH : H ≠ 0) (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hs0 : (1 - X ^ 2 * H ^ (-2 : ℤ)) *
      s0 = X ^ 2 * H ^ (-2 : ℤ) - x0 ^ 2 * X ^ 2 * y0 ^ (-2 : ℤ) * H ^ (-2 : ℤ))
    (hs2 : (X ^ (-2 : ℤ) - X ^ 2) * s2 = x0 ^ 2 * X ^ 4 - x1 ^ 2) (hsm : (1 - X ^ 2 * H ^ 2) * sm =
      x0 * X ^ 3 * y0 * H ^ 3 - x1 * X * y1 * H) (hsp : (1 - X ^ 2 * H ^ (-2 : ℤ)) * sp =
      x0 * X ^ 3 * y0⁻¹ * H ^ (-3 : ℤ) - x1 * X * y1⁻¹ * H⁻¹)
    (hst : (1 - X ^ 2 * H ^ (-2 : ℤ)) * st = -s2 + x0 * X ^ 3 * y0⁻¹ * H ^ (-3 : ℤ) * sm) :
    let f : ℂ := 1 - H ^ (-2 : ℤ); let U : ℂ := c0 * R * x2 * X * H⁻¹
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ 2 * H ^ 2) * (c0 * a0 * x0 ^ 3 * X ^ 3 * H ^ (-3 : ℤ) *
        f + c0 * a0 * f * x0 * X * y0 ^ 2 * H ^ (-5 : ℤ) * s0 + c0 * a0 * f ^ 2 * x0 * X *
        H ^ (-3 : ℤ) * s2 + c0 * a0 * f * H ^ (-5 : ℤ) * x0 * X * (x1 ^ 2 + (1 + X ^ (-2 : ℤ)) *
        s2) + (-(c0 * a0 * f * x0 ^ 2 * x1 * X ^ 3 * y1 * y0⁻¹ * H ^ (-7 : ℤ)) + c0 * a0 * f ^ 2 *
        x0 ^ 2 * X ^ 2 * y0⁻¹ * H ^ (-6 : ℤ) * sm) + (-(c0 * a0 * f * x1 * X * y0 * y1 *
        H ^ (-5 : ℤ)) + c0 * a0 * f ^ 2 * y0 * H ^ (-4 : ℤ) * (x0 * X * y0 * H + sm)) * s0 +
        (f * x0 ^ 2 * X ^ 2 * y1 * y0⁻¹ * H ^ (-4 : ℤ) * U + c0 * a0 * f ^ 2 * x0 ^ 2 * X ^ 2 *
        y0⁻¹ * H ^ (-4 : ℤ) * sm) + (f * y0 * y1 * H ^ (-2 : ℤ) * U + c0 * a0 * f ^ 2 * y0 *
        H ^ (-2 : ℤ) * (x0 * X * y0 * H + sm)) * s0 + (-(c0 * a0 * f * x0 * x1 * X ^ 2 * y1 *
        H ^ (-6 : ℤ) * sp) + c0 * a0 * f ^ 2 * x0 * X * H ^ (-5 : ℤ) * st) + (-(x0 * x1 * X ^ 2 *
        H ^ (-6 : ℤ) * U) + f * x0 * X * y1 * H ^ (-3 : ℤ) * sp * U + c0 * a0 * f ^ 2 * x0 * X *
        H ^ (-3 : ℤ) * st)) =
      c0 * x0 * X ^ 3 * H ^ (-5 : ℤ) * (a0 * y0 ^ 2 * H ^ 2 * f * (1 - X ^ 2 * H ^ (-2 : ℤ)) *
        (1 - x1 * x0⁻¹ * (y1 * y0⁻¹)) + R * x2 * x0⁻¹ * (1 - X ^ 2 * H ^ 2) * (y0 * y1 * f - x0 *
          x1 * (1 - X ^ 2 * H ^ (-4 : ℤ)))) := by
  dsimp only; set f : ℂ := 1 - H ^ (-2 : ℤ); set d1 : ℂ := 1 - X ^ 2 * H ^ (-2 : ℤ)
  set d2 : ℂ := 1 - X ^ 2 * H ^ 2; set U : ℂ := c0 * R * x2 * X * H⁻¹
  set r0 : ℂ := X ^ 2 * H ^ (-2 : ℤ) - x0 ^ 2 * X ^ 2 * y0 ^ (-2 : ℤ) * H ^ (-2 : ℤ)
  set rm : ℂ := x0 * X ^ 3 * y0 * H ^ 3 - x1 * X * y1 * H
  have ht := congrArg (d2 * c0 * a0 * f ^ 2 * x0 * X * (H ^ (-5 : ℤ) + H ^ (-3 : ℤ)) * ·) hst
  have h2 := congrArg (d2 * c0 * a0 * f * x0 * X * H ^ (-5 : ℤ) * ·) hs2
  have hm := congrArg (c0 * a0 * f ^ 2 * x0 ^ 2 * X ^ 2 * y0⁻¹ * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) * ·)
    hsm
  have hp := congrArg (d2 * f * x0 * X * y1 * (-(c0 * a0 * x1 * X * H ^ (-6 : ℤ)) + H ^ (-3 : ℤ) *
    U) * ·) hsp
  have h0 := congrArg (d2 * (c0 * a0 * f * (x0 * X * y0 ^ 2 * H ^ (-5 : ℤ) - x1 * X * y0 * y1 *
    H ^ (-5 : ℤ) + f * y0 * (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (x0 * X * y0 * H)) + f * y0 * y1 *
    H ^ (-2 : ℤ) * U) * ·) hs0
  have h0m := congrArg (c0 * a0 * f ^ 2 * y0 * (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * ·)
    (show (d1 * s0) * (d2 * sm) = r0 * rm by rw [hs0, hsm])
  have hc2 : d1 * d2 * (c0 * a0 * f ^ 2 * x0 * X * H ^ (-3 : ℤ) + c0 * a0 * f * H ^ (-5 : ℤ) *
      x0 * X * (1 + X ^ (-2 : ℤ))) - d2 * c0 * a0 * f ^ 2 * x0 * X * (H ^ (-5 : ℤ) +
      H ^ (-3 : ℤ)) = d2 * c0 * a0 * f * x0 * X * H ^ (-5 : ℤ) * (X ^ (-2 : ℤ) - X ^ 2) := by
    simp only [f, d1, d2, zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring
  have hmc : d1 * (c0 * a0 * f ^ 2 * x0 ^ 2 * X ^ 2 * y0⁻¹ * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ))) +
      c0 * a0 * f ^ 2 * x0 * X * (H ^ (-5 : ℤ) + H ^ (-3 : ℤ)) * (x0 * X ^ 3 * y0⁻¹ * H ^ (-3 : ℤ))
      = c0 * a0 * f ^ 2 * x0 ^ 2 * X ^ 2 * y0⁻¹ * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) := by
    simp only [f, d1, zpow_neg, zpow_ofNat]; field_simp [hH, hy0]; ring
  suffices h : d1 * d2 * (c0 * a0 * x0 ^ 3 * X ^ 3 * H ^ (-3 : ℤ) * f + c0 * a0 * f *
      H ^ (-5 : ℤ) * x0 * X * x1 ^ 2 - c0 * a0 * f * x0 ^ 2 * x1 * X ^ 3 * y1 * y0⁻¹ *
      H ^ (-7 : ℤ) + f * x0 ^ 2 * X ^ 2 * y1 * y0⁻¹ * H ^ (-4 : ℤ) * U - x0 * x1 * X ^ 2 *
      H ^ (-6 : ℤ) * U) + d2 * c0 * a0 * f * x0 * X * H ^ (-5 : ℤ) * (x0 ^ 2 * X ^ 4 - x1 ^ 2) +
      c0 * a0 * f ^ 2 * x0 ^ 2 * X ^ 2 * y0⁻¹ * (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) * rm + d2 * f * x0 *
      X * y1 * (-(c0 * a0 * x1 * X * H ^ (-6 : ℤ)) + H ^ (-3 : ℤ) * U) * (x0 * X ^ 3 * y0⁻¹ *
      H ^ (-3 : ℤ) - x1 * X * y1⁻¹ * H⁻¹) + d2 * (c0 * a0 * f * (x0 * X * y0 ^ 2 * H ^ (-5 : ℤ) -
      x1 * X * y0 * y1 * H ^ (-5 : ℤ) + f * y0 * (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (x0 * X * y0 *
      H)) + f * y0 * y1 * H ^ (-2 : ℤ) * U) * r0 + c0 * a0 * f ^ 2 * y0 * (H ^ (-4 : ℤ) +
      H ^ (-2 : ℤ)) * (r0 * rm) = c0 * x0 * X ^ 3 * H ^ (-5 : ℤ) * (a0 * y0 ^ 2 * H ^ 2 * f * d1 *
      (1 - x1 * x0⁻¹ * (y1 * y0⁻¹)) + R * x2 * x0⁻¹ * d2 * (y0 * y1 * f - x0 * x1 * (1 - X ^ 2 *
      H ^ (-4 : ℤ)))) by
    linear_combination ht + s2 * hc2 + h2 + (d2 * sm) * hmc + hm + hp + h0 + h0m + h
  simp only [f, d1, d2, U, r0, rm, zpow_neg, zpow_ofNat]; field_simp [hX, hH, hx0, hy0, hy1]; ring

section WithUnits
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
local notation "PT" => partTerm h2u ϖ α
local notation "CN" => cN h2u ϖ
local notation "A0" => aU h2u ϖ α 0
local notation "KK" => K0 h2u ϖ α
local notation "UT" => uT h2u ϖ α
local notation "XC" => xiChi h2u ϖ α
private lemma xi_prod_01 : (A0 * CN) * (A0 * fH F * CN) = fH F := by
  have hc2 := chiNegOne_sq h2u ϖ; have ha02 := chiUnit_sq h2u ϖ (α 0)
  linear_combination fH F * (CN ^ 2 * ha02 + hc2)
private lemma xi12_of_ge {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {a : Fin 3} (ha : a = 1 ∨ a = 2)
    {lam : ℤ} (hlo : -e 1 ≤ lam) (hhi : lam ≤ -e 0 - 1) :
    XC e a lam = if ¬ (2 : ℤ) ∣ (e 0 - lam) then A0 * fH F * CN else 0 := by
  have h := xiFactorChi_three_1_2_of_ge h2u ϖ α he12 hlo hhi
  rcases ha with rfl | rfl <;> [exact h.1; exact h.2]
private lemma rho1_bd {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) :
    rhoTildeTwo 1 S1 e (-e 1 - 1) = e 0 - e 1 - 2 := by
  rw [(rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega), min_eq_left (by omega)]
  ring
private lemma rho1_ge {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) {l : ℤ}
    (h1 : -e 1 ≤ l) (h2 : l ≤ -e 0 - 2) : rhoTildeTwo 1 S1 e l = e 0 + l := by
  rw [(rhoTildeTwo_three_vals he01 he12).2.1 l (by omega) (by omega), min_eq_right (by omega),
    add_zero]
private lemma rho2_ge {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) {l : ℤ}
    (h1 : -e 1 ≤ l) (h2 : l ≤ -e 0 - 2) : rhoTildeTwo 1 S2 e l = e 0 + l := by
  rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l (by omega) (by omega), min_eq_right (by omega),
    min_eq_right (by omega), add_zero, add_zero]
private lemma partTerm_len1_eq (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3))
    (hcross : sigmaCrossing σ [S012] = 0) : PT e s σ [S012] = fH F ^ twoCycleCount σ *
      Hq F ^ (-2 * (twoCycleCount σ : ℤ)) * ∑ l₀ ∈ Icc (-blockLowerBound σ S012 e) (-1),
        CN ^ l₀ * Xq F s ^ (-3 * l₀) * Hq F ^ rhoTildeTwo σ S012 e l₀ *
          ∏ i ∈ S012.filter (fun i ↦ σ i = i), XC e i l₀ := by
  rw [partTerm_def, partitionInversion_three_zero_vals.1, hcross, add_zero, add_zero,
    q_inv_eq_H_neg_two, q_neg_zpow (qC F), show ([S012]).length = 1 by rfl,
    sum_nuIndexSet_three_len1]; congr 1; refine sum_congr rfl fun l₀ _ ↦ ?_
  rw [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero,
    show tailCount [S012] 0 = 3 by simp [tailCount_def],
    show (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} by decide, sum_singleton]
  dsimp only; rw [cpow_part_factor q0, zpow_sq_eq (chiNegOne_sq h2u ϖ)
    (even_iff_two_dvd.mpr ⟨l₀, by push_cast; ring⟩)]; ring_nf
private lemma partTerm_len2_eq (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3))
    (A B : Finset (Fin 3)) (hsum : A.card + B.card = 3) (hB : B.card = 1 ∨ B.card = 2) :
    PT e s σ [A, B] = fH F ^ twoCycleCount σ *
      Hq F ^ (-2 * (twoCycleCount σ + partitionInversion [A, B] + sigmaCrossing σ [A, B] : ℤ)) *
      ∑ l₀ ∈ Icc (-blockLowerBound σ A e) (-2), ∑ l₁ ∈ Icc (max (-blockLowerBound σ B e)
        (l₀ + 1)) (-1), CN ^ (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)) * Xq F s ^ (-(3 * l₀ +
          (l₁ - l₀) * (B.card : ℤ))) * Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ +
          rhoTildeTwo σ B e l₁) * (∏ i ∈ A.filter (fun i ↦ σ i = i), XC e i l₀) *
          (∏ i ∈ B.filter (fun i ↦ σ i = i), XC e i l₁) := by
  have hc0 := chiNegOne_ne_zero h2u ϖ; have hB2 : (B.card : ℤ) * (3 - (B.card : ℤ)) = 2 := by
    rcases hB with h | h <;> rw [h] <;> norm_num
  rw [partTerm_def, q_inv_eq_H_neg_two, q_neg_zpow (qC F), show ([A, B] :
      List (Finset (Fin 3))).length = 2 by rfl, sum_nuIndexSet_three_len2, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_cons_zero]; push_cast; congr 1
  refine sum_congr rfl fun l₀ _ ↦ sum_congr rfl fun l₁ _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, show (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} by decide,
    show (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} by decide, sum_singleton,
    sum_pair (by decide : (0 : Fin 2) ≠ 1), show tailCount [A, B] 0 = 3 by simp [tailCount_def,
      hsum], show tailCount [A, B] 1 = B.card by simp [tailCount_def], cpow_part_factor q0,
    cpow_part_factor q0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel,
    show ((3 : ℕ) : ℤ) = 3 by rfl]
  rw [show ∀ a1 x1 h1 p1 a2 x2 h2 p2 : ℂ, (a1 * (x1 * h1) * p1) * (a2 * (x2 * h2) * p2) =
      (a1 * a2) * (x1 * x2) * (h1 * h2) * p1 * p2 by intros; ring,
    zeq1 hc0 (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)), zeq1 (xq0 s) (-(3 * l₀ + (l₁ - l₀) *
    (B.card : ℤ))), zeq1 hq0 (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ + rhoTildeTwo σ B e l₁)
      (by rw [mul_assoc (l₁ - l₀), hB2]; ring)]
private lemma partTerm_len2_id_eq {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (s : ℂ) (A B : Finset (Fin 3)) (hsum : A.card + B.card = 3)
    (hB : B.card = 1 ∨ B.card = 2) (h0B : (0 : Fin 3) ∈ B) :
    PT e s 1 [A, B] = Hq F ^ (-2 * (partitionInversion [A, B] : ℤ)) *
      ∑ l₀ ∈ Icc (-blockLowerBound 1 A e) (-e 0 - 2), CN ^ (3 * l₀ + (-e 0 - 1 - l₀) *
        (B.card : ℤ)) * Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * (B.card : ℤ))) * Hq F ^ (2 *
        (-e 0 - 1 - l₀) + rhoTildeTwo 1 A e l₀ + rhoTildeTwo 1 B e (-e 0 - 1)) *
        (∏ i ∈ A, XC e i l₀) * (∏ i ∈ B, XC e i (-e 0 - 1)) := by
  have hblB : blockLowerBound (1 : Equiv.Perm (Fin 3)) B e = e 0 + 1 := blockLowerBound_eq_of_le
    (a := 0) h0B (by simp) fun i _ ↦ by fin_cases i <;> simp <;> omega
  have hfl (S : Finset (Fin 3)) : S.filter (fun i ↦ (1 : Equiv.Perm (Fin 3)) i = i) = S := by
    ext i; simp
  rw [partTerm_len2_eq h2u ϖ α e s 1 A B hsum hB, twoCycleCount_three_eq.1,
    sigmaCrossing_three_zero_vals.1, pow_zero, one_mul, Nat.cast_zero, zero_add, add_zero, hblB,
    show -(e 0 + 1) = -e 0 - 1 by ring, hfl A, hfl B]
  congr 1; rw [show Icc (-blockLowerBound 1 A e) (-e 0 - 2) = (Icc (-blockLowerBound 1 A e)
    (-2)).filter (· ≤ -e 0 - 2) by ext x; simp only [mem_Icc, mem_filter]; omega, sum_filter]
  refine sum_congr rfl fun l₀ _ ↦ sum_Icc_eq_neg_e0_sub_one he0 l₀ _ fun l₁ hl₁ ↦ ?_
  rw [Finset.prod_eq_zero h0B (xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₁ 0), mul_zero]
private lemma partTerm_len2_swap_tail {e : Fin 3 → ℤ} (_he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (B : Finset (Fin 3))
    (hsum : ({a} : Finset (Fin 3)).card + B.card = 3) (hB2 : B.card = 2) (h2c : twoCycleCount σ = 1)
    (hcr : sigmaCrossing σ [{a}, B] = 0) (hσa : σ a = a) (hσB : ∀ i ∈ B, σ i ≠ i)
    (hmax : ∀ l₀, -e a - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 → max (-blockLowerBound σ B e) (l₀ + 1) = -e 0)
    (h00 : e 0 = 0 → blockLowerBound σ B e = 0 ∨ a = 0)
    (hρB : ∀ l₁, -e 0 ≤ l₁ → rhoTildeTwo σ B e l₁ = 0) :
    PT e s σ [{a}, B] = fH F * Hq F ^ (-2 * (1 + (partitionInversion [{a}, B] : ℤ))) *
      (∑ l₀ ∈ Icc (-e a - 1) (-e 0 - 1), CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (-2 * l₀ +
        rhoTildeTwo σ {a} e l₀) * XC e a l₀) * sS F s e := by
  have hc2 := chiNegOne_sq h2u ϖ; have hblA : blockLowerBound σ {a} e = e a + 1 :=
    blockLowerBound_eq_of_le (a := a) (Finset.mem_singleton_self a) (by simp [hσa]) fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi, hσa]; simp
  have hfA : ({a} : Finset (Fin 3)).filter (fun i ↦ σ i = i) = {a} := by
    ext i; simp only [mem_filter, Finset.mem_singleton]; exact ⟨(·.1), fun h ↦ ⟨h, h ▸ hσa⟩⟩
  rw [partTerm_len2_eq h2u ϖ α e s σ {a} B hsum (Or.inr hB2), h2c, hcr, hblA, hfA,
    Finset.filter_eq_empty_iff.mpr hσB]; simp only [pow_one, Nat.cast_one, prod_singleton,
    prod_empty, mul_one, hB2, show -(e a + 1) = -e a - 1 by ring, Nat.cast_zero, add_zero]
  by_cases he00 : e 0 = 0
  · dsimp only [sS]; rw [he00, s11_def, show Icc (-0 : ℤ) (-1) = ∅ by simp, sum_empty, mul_zero]
    rcases h00 he00 with hbl0 | rfl
    · rw [hbl0, sum_eq_zero fun l₀ hl₀ ↦ by rw [Icc_eq_empty (by rw [mem_Icc] at hl₀; omega),
        sum_empty], mul_zero]
    · rw [he00, show Icc (-(0 : ℤ) - 1) (-2) = ∅ by simp, sum_empty, mul_zero]
  · rw [← sum_subset (fun x hx ↦ by rw [mem_Icc] at hx ⊢; omega :
        Icc (-e a - 1) (-e 0 - 1) ⊆ Icc (-e a - 1) (-2)) fun l₀ hl₀ hnm ↦ by
      rw [mem_Icc] at hl₀; simp only [mem_Icc, not_and, not_le] at hnm
      exact sum_eq_zero fun _ _ ↦ by
        rw [xiChi_eq_zero_of_le h2u ϖ α he01 he12 (by omega) a, mul_zero]]
    conv_rhs => rw [mul_assoc, sum_mul]
    congr 1; refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀; dsimp only [sS]
    rw [hmax l₀ hl₀.1 hl₀.2, s11_def, mul_sum]; refine sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [hρB l₁ (mem_Icc.mp hl₁).1, add_zero, zpow_sq_eq hc2 ⟨l₁, by push_cast; ring⟩,
      show Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ))) = Xq F s ^ (-l₀) * ((Xq F s)⁻¹ ^
        (2 * l₁)) by rw [inv_zpow, ← zpow_neg, ← zpow_add₀ (xq0 s)]; congr 1; push_cast; ring,
      zs hq0 (2 * (l₁ - l₀) + rhoTildeTwo σ {a} e l₀) (-2 * l₀ + rhoTildeTwo σ {a} e l₀) (2 * l₁),
      mul_zpow]; ring
private lemma partTerm_len3_eq {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (s : ℂ) (a b : Fin 3) : PT e s 1 [{a}, {b}, S0] = Hq F ^ (-2 * (partitionInversion
      [{a}, {b}, S0] : ℤ)) * ∑ l₀ ∈ Icc (-e a - 1) (-e 0 - 2), ∑ l₁ ∈ Icc (max (-e b - 1) (l₀ + 1))
        (-e 0 - 2), CN ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) * Hq F ^ (-2 * e 0 -
          2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ - 1) * XC e a l₀ *
          XC e b l₁ * (A0 * CN) := by
  have hc0 := chiNegOne_ne_zero h2u ϖ
  have htc : tailCount ([{a}, {b}, S0] : List (Finset (Fin 3))) 0 = 3 ∧ tailCount ([{a}, {b}, S0] :
      List (Finset (Fin 3))) 1 = 2 ∧ tailCount ([{a}, {b}, S0] : List (Finset (Fin 3))) 2 = 1 := by
    simp [tailCount_def]
  have hs (f : Fin 3 → ℤ) : (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), f j = f 0) ∧
      (∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), f j = f 0 + f 1) ∧
      (∑ j ∈ Finset.univ.filter (· ≤ (2 : Fin 3)), f j = f 0 + f 1 + f 2) := by
    simp [Finset.sum_filter, Fin.sum_univ_three, add_assoc]
  rw [partTerm_def, twoCycleCount_three_eq.1, sigmaCrossing_three_zero_vals.1]
  simp only [pow_zero, one_mul, zero_add, add_zero, q_neg_zpow (qC F)]
  rw [show ([{a}, {b}, S0] : List (Finset (Fin 3))).length = 3 by rfl, sum_nuIndexSet_three_len3]
  simp only [List.getD_cons_zero, List.getD_cons_succ, blockLowerBound_of_nonempty,
    singleton_nonempty, inf'_singleton, Equiv.Perm.one_apply, lt_self_iff_false, ↓reduceIte,
    show ∀ z : ℤ, -(z + 1) = -z - 1 from fun z ↦ by ring, filter_true]
  congr 1; rw [← sum_Icc_cut_tri (by omega : -e 0 - 2 ≤ -2)]; refine sum_congr rfl fun l₀ _ ↦ ?_
  rw [show Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2) = (Icc (max (-e b - 1) (l₀ + 1)) (-2)).filter
    (· ≤ -e 0 - 2) by ext x; simp only [mem_Icc, mem_filter]; omega, sum_filter]
  refine sum_congr rfl fun l₁ _ ↦ ?_; rw [sum_Icc_eq_neg_e0_sub_one he0]
  · split_ifs with hl₁
    · rw [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, (hs _).1, (hs _).2.1,
        (hs _).2.2]; simp only [List.getD_cons_zero, List.getD_cons_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [htc.1, htc.2.1, htc.2.2, show l₀ + (l₁ - l₀) = l₁ by ring, show l₁ + (-e 0 - 1 - l₁) =
          -e 0 - 1 by ring, cpow_part_factor q0, cpow_part_factor q0, cpow_part_factor q0,
        (rhoTildeTwo_three_vals he01 he12).1, prod_singleton, prod_singleton, prod_singleton,
        xiFactorChi_three_0 h2u ϖ α he01 he12, show ∀ a1 x1 h1 p1 a2 x2 h2 p2 a3 x3 h3 p3 : ℂ,
          (a1 * (x1 * h1) * p1) * (a2 * (x2 * h2) * p2) * (a3 * (x3 * h3) * p3) =
            (a1 * a2 * a3) * (x1 * x2 * x3) * (h1 * h2 * h3) * p1 * p2 * p3 by intros; ring,
        zeq3 hc0 (l₀ + l₁ - e 0 - 1) (by push_cast; ring), zeq3 (xq0 s) (e 0 + 1 - l₀ - l₁)
          (by push_cast; ring), zeq3 hq0 (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ +
          rhoTildeTwo 1 {b} e l₁ - 1) (by push_cast; ring)]
    · rfl
  · intro l₂ hl₂; refine Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) ?_
    rw [Fin.val_two, (hs _).2.2]; simp only [List.getD_cons_succ, List.getD_cons_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; rw [show l₀ + (l₁ - l₀) + (l₂ - l₁) = l₂ by ring, prod_singleton,
      xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₂ 0, mul_zero]
private lemma sum_xi_geo_S0 {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2)
    (b : ℤ) (hb : b ≤ -e 0 - 1) (X : ℂ) {H : ℂ} (hH : H ≠ 0) : ∑ l₀ ∈ Icc (-e 1) b,
      CN ^ l₀ * X ^ (-l₀) * H ^ (e 0 - l₀) * XC e a l₀ = KK e * fH F * H ^ e 0 *
        ∑ l₀ ∈ (Icc (-e 1) b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)), (X⁻¹ * H⁻¹) ^ l₀ := by
  rw [mul_sum, sum_filter]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
  rw [xi12_of_ge h2u ϖ α he12 ha hl₀.1 (hl₀.2.trans hb)]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
      zs hH (e 0 - l₀) (e 0) (-l₀), zneg_inv, zneg_inv, mul_zpow, show ∀ c0 x1 h0 h1 a0 f : ℂ,
        c0 ^ l₀ * x1 * (h0 * h1) * (a0 * f * c0) = (c0 ^ l₀ * c0) * a0 * f * h0 * (x1 * h1) by
        intros; ring, zpow_sq_mul (chiNegOne_sq h2u ϖ) (e 0) (even_iff_two_dvd.mpr (by omega))]
  · simp [hp]
private lemma sum_xi_S0_hi {e : Fin 3 → ℤ} (_hlt : e 0 < e 1) (he12 : e 1 ≤ e 2) (a : Fin 3)
    (ha : a = 1 ∨ a = 2) (s : ℂ) : ∑ l₀ ∈ Icc (-e 1) (-e 0 - 1), CN ^ l₀ * Xq F s ^ (-l₀) *
      Hq F ^ (-2 * l₀ + (e 0 + l₀)) * XC e a l₀ =
      KK e * fH F * Hq F ^ e 0 * (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) + sLM F s e) := by
  have hs := sum_xi_geo_S0 h2u ϖ α he12 a ha (-e 0 - 1) le_rfl (Xq F s) (hq0 (F := F))
  rw [show (Icc (-e 1) (-e 0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)) = insert (-e 0 - 1)
      ((Icc (-e 1) (-e 0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k))) by
      ext k; simp only [mem_filter, mem_Icc, mem_insert]; omega,
    sum_insert (by simp [mem_filter, mem_Icc]; omega), ← sLo_def, mul_zpow, ← zneg_inv, ← zneg_inv,
    show -(-e 0 - 1) = e 0 + 1 by ring, ← zpow_neg_one (Xq F s), ← zpow_neg_one (Hq F)] at hs
  simpa only [show ∀ l₀ : ℤ, -2 * l₀ + (e 0 + l₀) = e 0 - l₀ from fun l₀ ↦ by ring] using hs
private lemma sum_xi_S0_lo {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2)
    (s : ℂ) : ∑ l₀ ∈ Icc (-e 1) (-e 0 - 2), CN ^ (3 * l₀ + (-e 0 - 1 - l₀) * 2) *
      Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) * Hq F ^ (2 * (-e 0 - 1 - l₀) + (e 0 + l₀) +
        (-2)) * XC e a l₀ = KK e * fH F * Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-e 0 - 4) * sLM F s e
      := by
  have hs := sum_xi_geo_S0 h2u ϖ α he12 a ha (-e 0 - 2) (by omega) (Xq F s) (hq0 (F := F))
  rw [← sLo_def, ← zpow_neg_one (Xq F s), ← zpow_neg_one (Hq F)] at hs
  rw [show ∑ l₀ ∈ Icc (-e 1) (-e 0 - 2), _ = Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-2 * e 0 - 4) *
      ∑ l₀ ∈ Icc (-e 1) (-e 0 - 2), CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (e 0 - l₀) * XC e a l₀ by
      rw [mul_sum]; refine sum_congr rfl fun l₀ _ ↦ ?_
      rw [zpow_sq_eq (chiNegOne_sq h2u ϖ) (b := l₀) ⟨-e 0 - 1, by ring⟩, zs (xq0 s)
          (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) (2 * e 0 + 2) (-l₀),
        zs hq0 (2 * (-e 0 - 1 - l₀) + (e 0 + l₀) + (-2)) (-2 * e 0 - 4) (e 0 - l₀)]; ring,
    hs, show ∀ f x0 h0 h1 s0 : ℂ, x0 * h0 * (f * h1 * s0) = f * x0 * (h0 * h1) * s0 by intros; ring,
    zeq1 hq0 (-e 0 - 4)]
private lemma sum_xi_S1_lo {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2)
    (s : ℂ) : ∑ l₁ ∈ Icc (-e 1) (-e 0 - 2), CN ^ (l₁ - e 0) * Xq F s ^ (-l₁) * Hq F ^ l₁ *
      XC e a l₁ = A0 * fH F * sLP F s e := by
  dsimp only [sLP]; rw [sLo_def, mul_sum, sum_filter]; refine sum_congr rfl fun l₁ hl₁ ↦ ?_
  rw [mem_Icc] at hl₁; rw [xi12_of_ge h2u ϖ α he12 ha hl₁.1 (by omega)]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₁)
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    rw [show Xq F s ^ (-l₁) = (Xq F s ^ (-1 : ℤ)) ^ l₁ by rw [← zpow_mul]; congr 1; ring,
      mul_zpow, show ∀ c0 x1 h1 a0 f : ℂ, c0 ^ (l₁ - e 0) * x1 * h1 * (a0 * f * c0) =
        (c0 ^ (l₁ - e 0) * c0) * a0 * f * (x1 * h1) by intros; ring,
      zpow_sq_mul (chiNegOne_sq h2u ϖ) 0 (even_iff_two_dvd.mpr (by omega)), zpow_zero, one_mul]
  · simp [hp]
private lemma sum_xi_tri_bulk_rho {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (a b : Fin 3) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (s : ℂ) :
    ∑ l₀ ∈ Icc (-e 1) (-e 0 - 2), ∑ l₁ ∈ Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
      CN ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) * Hq F ^ (-2 * e 0 - 2 - 2 * l₀ +
        rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ - 1) * XC e a l₀ * XC e b l₁ *
        (A0 * CN) = KK e * fH F ^ 2 * Xq F s ^ (e 0 + 1) * Hq F ^ (-3 : ℤ) * sT F s e := by
  have hc2 := chiNegOne_sq h2u ϖ; have hc0 := ne_zero_of_sq_eq_one hc2
  have hrho {c : Fin 3} (hc : c = 1 ∨ c = 2) {l : ℤ} (hl1 : -e 1 ≤ l) (hl2 : l ≤ -e 0 - 2) :
      rhoTildeTwo 1 {c} e l = e 0 + l := by
    rcases hc with rfl | rfl <;> [exact rho1_ge he01 he12 hl1 hl2; exact rho2_ge he01 he12 hl1 hl2]
  dsimp only [sT]; rw [sTri_def, mul_sum, sum_filter]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [mem_Icc] at hl₀; rw [show max (-e b - 1) (l₀ + 1) = l₀ + 1 by
      rcases hb with rfl | rfl <;> exact max_eq_right (by omega),
    xi12_of_ge h2u ϖ α he12 ha hl₀.1 (by omega)]
  by_cases hp0 : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]; rw [mul_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun l₁ hl₁ ↦ ?_; rw [mem_Icc] at hl₁
    rw [xi12_of_ge h2u ϖ α he12 hb (by omega) (by omega)]
    by_cases hp1 : ¬ (2 : ℤ) ∣ (e 0 - l₁)
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
      rw [hrho ha hl₀.1 hl₀.2, hrho hb (by omega) hl₁.2, mul_zpow, mul_zpow,
        zs3 (xq0 s) (e 0 + 1 - l₀ - l₁) (e 0 + 1) (-l₀) (-l₁), zneg_inv, zneg_inv,
        zs3 hq0 (-2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀) + (e 0 + l₁) - 1) (-3) (-l₀) l₁,
        zneg_inv (Hq F) l₀, show ∀ c0 a0 f x0 h0 : ℂ, c0 ^ (l₀ + l₁ - e 0 - 1) * x0 * h0 *
          (a0 * f * c0) * (a0 * f * c0) * (a0 * c0) = (c0 ^ (l₀ + l₁ - e 0 - 1) * c0 * c0 * c0) *
          (a0 ^ 2 * a0) * f ^ 2 * x0 * h0 by intros; ring,
        show CN ^ (l₀ + l₁ - e 0 - 1) * CN * CN * CN = CN ^ e 0 by
          rw [← zpow_add_one₀ hc0, ← zpow_add_one₀ hc0, ← zpow_add_one₀ hc0]
          exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by omega)), chiUnit_sq h2u ϖ (α 0)]; ring
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp1, mul_zero, zero_mul]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp0, mul_zero, zero_mul, sum_const_zero]
private lemma d0_part_swap12 {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (s : ℂ) : PT e s sw12 [S0, S12] = KK e * fH F * Xq F s ^ (e 0 + 1) * Hq F ^ (2 * e 0 - 5) *
      sS F s e := by
  have hmax : ∀ l₀, -e 0 - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 → max (-blockLowerBound sw12 S12 e) (l₀ + 1) =
      -e 0 := fun l₀ _ h2 ↦ by
    rw [(blockLowerBound_three_vals he01 he12).2.2.2.1, show l₀ + 1 = -e 0 by omega]
    exact max_eq_right (by omega)
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s sw12 0 S12 rfl rfl
      twoCycleCount_three_eq.2.2.2 sigmaCrossing_three_zero_vals.2.2.1 (by decide)
      (fun i hi ↦ by rcases mem_insert.mp hi with rfl | hi <;> [decide;
        (rw [Finset.mem_singleton.mp hi]; decide)]) hmax (fun _ ↦ Or.inr rfl)
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.1, partitionInversion_three_zero_vals.2.1,
    Icc_self, sum_singleton, (rhoTildeTwo_three_vals he01 he12).2.2.2.1,
    xiFactorChi_three_0 h2u ϖ α he01 he12, show -(-e 0 - 1) = e 0 + 1 by ring,
    show ∀ f1 h1 c0 x1 h2 a0 s0 : ℂ, f1 * h1 * (c0 ^ (-e 0 - 1) * x1 * h2 * (a0 * c0)) * s0 =
      (c0 ^ (-e 0 - 1) * c0) * a0 * f1 * x1 * (h1 * h2) * s0 by intros; ring,
    zpow_sq_mul (chiNegOne_sq h2u ϖ) (e 0) ⟨-e 0, by ring⟩,
    zeq1 hq0 (2 * e 0 - 5) (by push_cast; ring)]
private lemma d0_part_swap02 {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (s : ℂ) : PT e s sw02 [S1, S02] = fH F * Hq F ^ (-4 : ℤ) * (∑ l₀ ∈ Icc (-e 1 - 1) (-e 0 - 1),
      CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (-2 * l₀ + (e 0 + l₀ + min (e 1 + l₀) 0)) * XC e 1 l₀) *
      sS F s e := by
  have hbl := (blockLowerBound_three_vals he01 he12).2.2.2.2.1
  have hρ := rhoTildeTwo_three_vals he01 he12
  have hmax : ∀ l₀, -e 1 - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 → max (-blockLowerBound sw02 S02 e) (l₀ + 1) =
      -e 0 := fun _ _ _ ↦ by rw [hbl]; exact max_eq_left (by omega)
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s sw02 1 S02 rfl rfl
      twoCycleCount_three_eq.2.2.1 sigmaCrossing_three_zero_vals.2.2.2.2.1 (by decide)
      (fun i hi ↦ by rcases mem_insert.mp hi with rfl | hi <;> [decide;
        (rw [Finset.mem_singleton.mp hi]; decide)]) hmax (fun he00 ↦ Or.inl (by rw [hbl, he00]))
      hρ.2.2.2.2.2.2.2.1, partitionInversion_three_zero_vals.2.2.2.1]
  simp only [Nat.cast_one, show (-2 * (1 + 1) : ℤ) = -4 by rfl]; congr 2
  exact sum_congr rfl fun l₀ hl₀ ↦ by rw [hρ.2.2.2.2.2.2.1 l₀ (mem_Icc.mp hl₀).1 (mem_Icc.mp hl₀).2]
private lemma d0_part_swap01 {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (s : ℂ) : PT e s sw01 [S2, S01] = fH F * Hq F ^ (-2 : ℤ) * (∑ l₀ ∈ Icc (-e 2 - 1) (-e 0 - 1),
      CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (-2 * l₀ + (e 0 + l₀ + min (e 1 + l₀) 0 + min (e 2 + l₀)
      0)) * XC e 2 l₀) * sS F s e := by
  have hbl := (blockLowerBound_three_vals he01 he12).2.2.2.2.2
  have hρ := rhoTildeTwo_three_vals he01 he12
  have hmax : ∀ l₀, -e 2 - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 → max (-blockLowerBound sw01 S01 e) (l₀ + 1) =
      -e 0 := fun _ _ _ ↦ by rw [hbl]; exact max_eq_left (by omega)
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s sw01 2 S01 rfl rfl twoCycleCount_three_eq.2.1
      sigmaCrossing_three_zero_vals.2.2.2.2.2 (by decide) (fun i hi ↦ by rcases mem_insert.mp hi
        with rfl | hi <;> [decide; (rw [Finset.mem_singleton.mp hi]; decide)]) hmax
      (fun he00 ↦ Or.inl (by rw [hbl, he00])) hρ.2.2.2.2.2.2.2.2.2.1,
    partitionInversion_three_zero_vals.2.2.2.2.1]
  simp only [Nat.cast_zero, add_zero, show (-2 * (1 : ℤ)) = -2 by rfl]; congr 2
  exact sum_congr rfl fun l₀ hl₀ ↦ by
    rw [hρ.2.2.2.2.2.2.2.2.1 l₀ (mem_Icc.mp hl₀).1 (mem_Icc.mp hl₀).2]
private lemma d0_sum_even_of_eq {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (h01 : e 0 = e 1) (hev : Even (e 0 + e 1)) (s : ℂ) :
    PT e s 1 [S012] + PT e s sw12 [S012] + PT e s sw12 [S0, S12] + PT e s 1 [S12, S0] +
        PT e s sw12 [S12, S0] + PT e s 1 [S1, S02] + PT e s sw02 [S1, S02] +
        PT e s 1 [S2, S01] + PT e s sw01 [S2, S01] + PT e s 1 [S1, S2, S0] +
        PT e s 1 [S2, S1, S0] =
      -(Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-6 : ℤ) * UT e s) +
        fH F * Hq F ^ (2 * e 0 - 2) * UT e s * sS F s e := by
  have hc2 := chiNegOne_sq h2u ϖ; have ha02 := chiUnit_sq h2u ϖ (α 0)
  have ⟨_, _, r2, _, _, _, _, _, _, _, _, _, r01e, r123e, _⟩ := rhoTildeTwo_three_vals he01 he12
  have ⟨_, _, _, _, pi201, _, _⟩ := partitionInversion_three_zero_vals
  have ⟨bl0, bl0s, bl12, bl12s, _, _⟩ := blockLowerBound_three_vals he01 he12
  have ⟨c1, _, _, c12⟩ := twoCycleCount_three_eq
  have ⟨sc1, sc12, _, _, _, _⟩ := sigmaCrossing_three_zero_vals
  have hx0 := xiFactorChi_three_0 h2u ϖ α he01 he12
  have hxz {l : ℤ} (hl : -e 0 ≤ l) (i : Fin 3) := xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl i
  have hbd1 : XC e 1 (-e 0 - 1) = -(A0 * Hq F ^ (-1 : ℤ) * CN) := by
    rw [h01]; exact (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev
  have hp4 : PT e s 1 [S12, S0] = 0 := by rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S12 S0
    rfl (Or.inl rfl) (Finset.mem_singleton_self 0), bl12, h01, Icc_eq_empty (by omega), sum_empty,
    mul_zero]
  have hp5 : PT e s sw12 [S12, S0] = 0 := by
    rw [partTerm_len2_eq h2u ϖ α e s sw12 S12 S0 rfl (Or.inl rfl), bl12s,
      blockLowerBound_three_single sw12 0 (by decide) e]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun l₀ hl₀ ↦ sum_eq_zero fun l₁ hl₁ ↦ by
      rw [mem_Icc] at hl₀; rw [mem_Icc, max_le_iff] at hl₁; rw [show S0.filter (fun i ↦
        sw12 i = i) = S0 by decide, prod_singleton, hxz (by omega) 0, mul_zero])
  have hp6 : PT e s 1 [S1, S02] = 0 := by rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S1 S02
    rfl (Or.inr rfl) (by decide), blockLowerBound_three_single 1 1 rfl e, h01,
    Icc_eq_empty (by omega), sum_empty, mul_zero]
  have hp10 : PT e s 1 [S1, S2, S0] = 0 := by rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 1 2,
    h01, Icc_eq_empty (by omega), sum_empty, mul_zero]
  have hp11 : PT e s 1 [S2, S1, S0] = 0 := by
    rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 2 1, h01]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun _ _ ↦ by rw [Icc_eq_empty (by omega), sum_empty])
  have hp7 : PT e s sw02 [S1, S02] = -(KK e * fH F * Xq F s ^ (e 0 + 1) * Hq F ^ (2 * e 0 - 5)) *
      sS F s e := by rw [d0_part_swap02 h2u ϖ α he0 he01 he12 s, ← h01, Icc_self, sum_singleton,
    min_eq_left (by omega : e 0 + (-e 0 - 1) ≤ 0), show e 0 + (-e 0 - 1) = -1 by ring, hbd1,
    show -(-e 0 - 1) = e 0 + 1 by ring, show ∀ f1 h1 c0 x1 h2 a0 h3 s0 : ℂ, f1 * h1 * (c0 ^
      (-e 0 - 1) * x1 * h2 * -(a0 * h3 * c0)) * s0 = -((c0 ^ (-e 0 - 1) * c0) * a0 * f1 * x1 *
      (h1 * h2 * h3)) * s0 by intros; ring, zpow_sq_mul hc2 (e 0) ⟨-e 0, by ring⟩,
    zeq3 hq0 (2 * e 0 - 5)]
  have hp9 : PT e s sw01 [S2, S01] = fH F * Hq F ^ (2 * e 0 - 2) * UT e s * sS F s e := by
    dsimp only [uT]; rw [d0_part_swap01 h2u ϖ α he0 he01 he12 s, h01, uTail_def]; congr 1
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
    rw [min_eq_left (by omega : e 1 + l₀ ≤ 0), show -2 * l₀ + (e 1 + l₀ + (e 1 + l₀) +
      min (e 2 + l₀) 0) = 2 * e 1 + min (e 2 + l₀) 0 by ring, zpow_add₀ hq0, show (2 * e 1 - 2 :
      ℤ) = (-2) + 2 * e 1 by ring, zpow_add₀ hq0]; ring
  have hp128 : PT e s 1 [S012] + PT e s sw12 [S012] + PT e s 1 [S2, S01] =
      -(Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-6 : ℤ) * UT e s) := by
    rw [partTerm_len1_eq h2u ϖ α e s 1 (sc1 _), partTerm_len1_eq h2u ϖ α e s sw12 sc12, c1, c12,
      bl0, bl0s, ite_eq_left_iff.mpr fun h ↦ absurd h01 h, show S012.filter (fun i ↦
        (1 : Equiv.Perm (Fin 3)) i = i) = S012 by decide, show S012.filter (fun i ↦
        sw12 i = i) = S0 by decide, sum_Icc_neg_e0_sub_one he0, sum_eq_zero fun l₀ hl₀ ↦ by
        rw [mem_Icc] at hl₀; rw [prod_singleton, hxz hl₀.1 0, mul_zero],
      prod_insert (by decide : (0 : Fin 3) ∉ S12), prod_pair (by decide : (1 : Fin 3) ≠ 2), r123e,
      ite_eq_left_iff.mpr fun h ↦ absurd h01 h, hx0, hbd1, xiFactorChi_three_2_eq_neg_one h2u ϖ α
        h01 he12, zpow_sq_eq hc2 (b := e 0 + 1) ⟨-e 0 - 1, by ring⟩, show -3 * (-e 0 - 1) =
        3 * e 0 + 3 by ring, partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S2 S01 rfl (Or.inr rfl)
        (by decide), pi201, blockLowerBound_three_single 1 2 rfl e, prod_pair (by decide :
        (0 : Fin 3) ≠ 1), r01e, ite_eq_left_iff.mpr fun h ↦ absurd h01 h, hx0, hbd1]
    · simp only [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, one_mul, mul_one, add_zero,
        Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat, prod_singleton,
        show -(e 2 + 1) = -e 2 - 1 by ring]
      rw [show (A0 * CN) * -(A0 * Hq F ^ (-1 : ℤ) * CN) = -(Hq F ^ (-1 : ℤ)) by
        linear_combination -(Hq F ^ (-1 : ℤ)) * (CN ^ 2 * ha02 + hc2)]
      dsimp only [uT]; by_cases h12 : e 1 = e 2
      · have ha01 : (A0 * aU h2u ϖ α 1) ^ 2 = 1 := by rw [mul_pow, chiUnit_sq, chiUnit_sq, mul_one]
        have ha03 : A0 ^ 3 = A0 := by rw [pow_succ, ha02, one_mul]
        simp only [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]; rw [Icc_eq_empty (by omega : ¬
          (-e 2 - 1 ≤ -e 0 - 2)), sum_empty, add_zero, uTail_even h2u ϖ α he01 he12 hev, h01,
          h12, zpow_odd_eq_self ha01 ⟨e 2, by ring⟩, zs (xq0 s) (3 * e 2 + 3) (2 * e 2 + 2)
          (e 2 + 1)]; ring_nf; simp only [hc2, ha03]; ring
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h12, mul_zero, zero_add]
        rw [uTail_def, icc_snoc (by omega : -e 2 - 1 ≤ -e 1 - 1), show -e 1 - 1 - 1 = -e 0 - 2 by
          omega, (xiFactorChi_three_2_of_ge h2u ϖ α he01 (by omega : -e 2 ≤ -e 1 - 1) le_rfl).1 hev,
          mul_zero, zero_add, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
        rw [r2 l₀ hl₀.1 (by omega), min_eq_left (by omega : e 1 + l₀ ≤ 0), zpow_sq_eq hc2 (b := l₀)
            ⟨-e 0 - 1, by ring⟩, zs (xq0 s) (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) (2 * e 0 + 2) (-l₀),
          show 2 * (-e 0 - 1 - l₀) + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0) + -3 =
            -5 + min (e 2 + l₀) 0 by omega, zpow_add₀ hq0, zs hq0 (-6) (-1) (-5)]; ring
    · intro l₀ hl; rw [Finset.prod_eq_zero (by decide : (0 : Fin 3) ∈ S012) (hxz hl 0), mul_zero]
  linear_combination hp128 + d0_part_swap12 h2u ϖ α he0 he01 he12 s + hp7 + hp4 + hp5 + hp6 +
    hp9 + hp10 + hp11
private lemma d0_even_hp11 {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hlt : e 0 < e 1) (hev : Even (e 0 + e 1)) (s : ℂ) : PT e s 1 [S2, S1, S0] =
      -(Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (-6 : ℤ) * ∑ l₀ ∈ Icc (-e 2 - 1) (-e 1 - 2),
          CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 * XC e 2 l₀) +
        fH F * Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) * sLP F s e * UT e s +
        KK e * fH F ^ 2 * Xq F s ^ (e 0 + 1) * Hq F ^ (-3 : ℤ) * sT F s e := by
  have hc2 := chiNegOne_sq h2u ϖ; have hc0 := ne_zero_of_sq_eq_one hc2
  have ha02 := chiUnit_sq h2u ϖ (α 0); have ⟨_, _, r2, _⟩ := rhoTildeTwo_three_vals he01 he12
  have hbd1 := (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev; have ⟨m, hm⟩ := hev
  rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 2 1, partitionInversion_three_zero_vals.2.2.2.2.2.2,
    icc_split1 (by omega : -e 2 - 1 ≤ -e 1) (by omega : -e 1 - 1 ≤ -e 0 - 2)]
  simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul]; congr 1
  · rw [sum_tri_split_le (by omega : -e 1 - 1 ≤ -e 0 - 2), show (-e 1 - 1 : ℤ) - 1 = -e 1 - 2 by
      ring, show (-e 1 - 1 : ℤ) + 1 = -e 1 by ring]; congr 1
    · rw [mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
      rw [r2 l₀ hl₀.1 (by omega), rho1_bd he01 he12, min_eq_left (by omega : e 1 + l₀ ≤ 0), hbd1,
        zpow_sq_eq hc2 (b := l₀) ⟨-m - 1, by omega⟩, zs (xq0 s) (e 0 + 1 - l₀ - (-e 1 - 1))
          (e 0 + e 1 + 2) (-l₀), show -2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀ + (e 1 + l₀) +
          min (e 2 + l₀) 0) + (e 0 - e 1 - 2) - 1 = -5 + min (e 2 + l₀) 0 by ring, zpow_add₀ hq0,
        zs hq0 (-6) (-1) (-5)]; ring_nf; simp only [hc2, ha02]; ring
    · dsimp only [uT]; rw [uTail_def, mul_comm _ (∑ l₀ ∈ Icc (-e 2 - 1) (-e 1 - 1), _), sum_mul]
      refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
      trans CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 * XC e 2 l₀ *
        (Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) * A0 * ∑ l₁ ∈ Icc (-e 1) (-e 0 - 2),
          CN ^ (l₁ - e 0) * Xq F s ^ (-l₁) * Hq F ^ l₁ * XC e 1 l₁)
      · rw [mul_sum, mul_sum]; refine sum_congr rfl fun l₁ hl₁ ↦ ?_; rw [mem_Icc] at hl₁
        rw [r2 l₀ hl₀.1 (by omega), rho1_ge he01 he12 hl₁.1 hl₁.2, min_eq_left (by omega :
            e 1 + l₀ ≤ 0), zs3 (xq0 s) (e 0 + 1 - l₀ - l₁) (-l₀) (e 0 + 1) (-l₁),
          zs3 hq0 (-2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0) +
            (e 0 + l₁) - 1) (min (e 2 + l₀) 0) (e 1 - 3) l₁]
        have hc : CN ^ (l₀ + l₁ - e 0 - 1) * CN = CN ^ l₀ * CN ^ (l₁ - e 0) := by
          rw [← zpow_add_one₀ hc0, ← zpow_add₀ hc0]; congr 1; ring
        linear_combination (Xq F s ^ (-l₀) * Xq F s ^ (e 0 + 1) * Xq F s ^ (-l₁) *
          Hq F ^ min (e 2 + l₀) 0 * Hq F ^ (e 1 - 3) * Hq F ^ l₁ * XC e 2 l₀ * XC e 1 l₁ * A0) * hc
      · rw [sum_xi_S1_lo h2u ϖ α he12 1 (Or.inl rfl) s]
        linear_combination (CN ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 * XC e 2 l₀ *
          Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) * fH F * sLP F s e) * ha02
  · exact sum_xi_tri_bulk_rho h2u ϖ α he01 he12 2 1 (Or.inr rfl) (Or.inl rfl) s
private lemma d0_even_lt_mul {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hlt : e 0 < e 1) (hev : Even (e 0 + e 1)) (s R : ℂ)
    (hR : UT e s = CN ^ e 0 * R * Xq F s ^ (e 2 + 1) * Hq F ^ (-1 : ℤ)) :
    (1 - Xq F s ^ 2 * Hq F ^ (-2 : ℤ)) * (1 - Xq F s ^ 2 * Hq F ^ 2) *
        (PT e s 1 [S012] + PT e s sw12 [S012] + PT e s sw12 [S0, S12] + PT e s 1 [S12, S0] +
          PT e s sw12 [S12, S0] + PT e s 1 [S1, S02] + PT e s sw02 [S1, S02] +
          PT e s 1 [S2, S01] + PT e s sw01 [S2, S01] + PT e s 1 [S1, S2, S0] +
          PT e s 1 [S2, S1, S0]) =
      CN ^ e 0 * Xq F s ^ e 0 * Xq F s ^ 3 * Hq F ^ (-5 : ℤ) * (A0 * (Hq F ^ e 0) ^ 2 * Hq F ^ 2 *
        fH F * (1 - Xq F s ^ 2 * Hq F ^ (-2 : ℤ)) * (1 - Xq F s ^ e 1 * (Xq F s ^ e 0)⁻¹ *
          (Hq F ^ e 1 * (Hq F ^ e 0)⁻¹)) + R * Xq F s ^ e 2 * (Xq F s ^ e 0)⁻¹ *
          (1 - Xq F s ^ 2 * Hq F ^ 2) * (Hq F ^ e 0 * Hq F ^ e 1 * fH F -
            Xq F s ^ e 0 * Xq F s ^ e 1 * (1 - Xq F s ^ 2 * Hq F ^ (-4 : ℤ)))) := by
  set X := Xq F s; set H := Hq F; have hX0 : X ≠ 0 := xq0 s; have hH0 : H ≠ 0 := hq0
  have hc2 := chiNegOne_sq h2u ϖ; have hc0 := ne_zero_of_sq_eq_one hc2
  have ha02 := chiUnit_sq h2u ϖ (α 0); have hc4 : CN ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2, one_pow]
  have ha03 : A0 ^ 3 = A0 := by rw [pow_succ, ha02, one_mul]
  have ⟨r0, _, r2, r120, _, r12b, _, _, _, _, r12i, r02e, r01e, r123e, r123l⟩ :=
    rhoTildeTwo_three_vals he01 he12
  have ⟨_, _, pi120, pi102, pi201, pi12, _⟩ := partitionInversion_three_zero_vals
  have ⟨bl0, bl0s, bl12, bl12s, _, _⟩ := blockLowerBound_three_vals he01 he12
  have ⟨c1, _, _, c12⟩ := twoCycleCount_three_eq
  have ⟨sc1, sc12, _, sc12b, _, _⟩ := sigmaCrossing_three_zero_vals
  have hx0 := xiFactorChi_three_0 h2u ϖ α he01 he12
  have hxz {l : ℤ} (hl : -e 0 ≤ l) (i : Fin 3) := xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl i
  have hbd1 : XC e 1 (-e 1 - 1) = -(A0 * H ^ (-1 : ℤ) * CN) :=
    (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev
  have ⟨m, hm⟩ := hev; have hxi12 (a : Fin 3) (ha : a = 1 ∨ a = 2) : XC e a (-e 0 - 1) =
      A0 * fH F * CN := by
    rw [xi12_of_ge h2u ϖ α he12 ha (by omega) le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (e 0 - (-e 0 - 1))) h]
  have hp12 : PT e s 1 [S012] + PT e s sw12 [S012] = KK e * X ^ (3 * e 0 + 3) * H ^ (-3 : ℤ) *
      fH F := by
    rw [partTerm_len1_eq h2u ϖ α e s 1 (sc1 _), partTerm_len1_eq h2u ϖ α e s sw12 sc12, c1, c12,
      bl0, bl0s, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, show S012.filter (fun i ↦
        (1 : Equiv.Perm (Fin 3)) i = i) = S012 by decide, show S012.filter (fun i ↦
        sw12 i = i) = S0 by decide, sum_Icc_neg_e0_sub_one he0, sum_Icc_neg_e0_sub_one he0,
      prod_insert (by decide : (0 : Fin 3) ∉ S12), prod_pair (by decide : (1 : Fin 3) ≠ 2),
      prod_singleton, r123e, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, r123l hlt, hx0,
      hxi12 1 (Or.inl rfl), hxi12 2 (Or.inr rfl), zpow_sq_eq hc2 (b := e 0 + 1) ⟨-e 0 - 1, by
        ring⟩, zpow_add_one₀ hc0, show -3 * (-e 0 - 1) = 3 * e 0 + 3 by ring]
    · simp only [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, one_mul, pow_one, Nat.cast_one,
        show (-2 * (1 : ℤ)) = -2 by norm_num]; ring_nf; simp only [hc2, hc4, ha03]; ring
    · intro l₀ hl; rw [prod_singleton, hxz hl 0, mul_zero]
    · intro l₀ hl; rw [Finset.prod_eq_zero (by decide : (0 : Fin 3) ∈ S012) (hxz hl 0), mul_zero]
  have hp5 : PT e s sw12 [S12, S0] = KK e * fH F * H ^ (-5 : ℤ) * X ^ (e 0 + 1) *
      (X ^ (2 * e 1) + (1 + X ^ (-2 : ℤ)) * sL2 F s e) := by
    rw [partTerm_len2_eq h2u ϖ α e s sw12 S12 S0 rfl (Or.inl rfl), c12, pi120, sc12b, bl12s,
      blockLowerBound_three_single sw12 0 (by decide) e, show S12.filter (fun i ↦
        sw12 i = i) = ∅ by decide, show S0.filter (fun i ↦ sw12 i = i) = S0 by decide]
    simp only [pow_one, Finset.card_singleton, Nat.cast_one, Nat.cast_zero, add_zero, prod_empty,
      prod_singleton, show -(e 0 + 1) = -e 0 - 1 by ring, show (-2 * (1 : ℤ)) = -2 by norm_num]
    trans fH F * H ^ (-2 : ℤ) * (KK e * H ^ (-3 : ℤ) * X ^ (e 0 + 1) *
        ∑ l₀ ∈ Icc (-e 1) (-e 0 - 2), (X ^ (-2 : ℤ)) ^ l₀)
    · congr 1; rw [show Icc (-e 1) (-e 0 - 2) = (Icc (-e 1) (-2)).filter (· ≤ -e 0 - 2) by
        ext x; simp only [mem_Icc, mem_filter]; omega, mul_sum, sum_filter]
      refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
      rw [sum_Icc_eq_neg_e0_sub_one he0 _ _ fun l₁ hl₁ ↦ by rw [hxz hl₁ 0, mul_zero]]
      split_ifs with hle
      · rw [r12b l₀ hl₀.1 hle, r120, hx0, show 2 * (-e 0 - 1 - l₀) + 2 * (e 0 + l₀) + -1 =
          (-3 : ℤ) by ring, show X ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * (1 : ℤ))) = X ^ (e 0 + 1) *
          (X ^ (-2 : ℤ)) ^ l₀ by rw [← zpow_mul, ← zpow_add₀ hX0]; congr 1; ring, zpow_sq_eq hc2
          (b := e 0 + 1) ⟨l₀ - e 0 - 1, by ring⟩, zpow_add_one₀ hc0]; ring_nf; simp only [hc2]; ring
      · ring
    dsimp only [sL2]; rw [sum_Icc_eq_sLo_even (zpow_ne_zero (-2) hX0) hlt hev, ← zpow_mul,
      show (-2 : ℤ) * (-e 1) = 2 * e 1 by ring, zs hH0 (-5) (-2) (-3)]; ring
  have hp6 : PT e s 1 [S1, S02] = -(KK e * fH F * X ^ (2 * e 0 + e 1 + 3) * H ^ (e 1 - e 0 - 7)) +
      KK e * fH F ^ 2 * X ^ (2 * e 0 + 2) * H ^ (-e 0 - 6) * sLM F s e := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S1 S02 rfl (Or.inr rfl) (by decide), pi102,
      blockLowerBound_three_single 1 1 rfl e, prod_pair (by decide : (0 : Fin 3) ≠ 2), hx0,
      r02e hlt, hxi12 2 (Or.inr rfl), xi_prod_01, show -(e 1 + 1) = -e 1 - 1 by ring,
      icc_cons1 (by omega : -e 1 - 1 ≤ -e 0 - 2), mul_add]
    simp only [Nat.cast_one, Finset.card_pair (by decide : (0 : Fin 3) ≠ 2), Nat.cast_ofNat,
      prod_singleton, show (-2 * (1 : ℤ)) = -2 by norm_num]; congr 1
    · rw [rho1_bd he01 he12, hbd1, zpow_sq_eq hc2 (b := e 0 + 1) ⟨-m - e 0 - 2, by omega⟩,
        zpow_add_one₀ hc0, show -(3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1)) * 2) = 2 * e 0 + e 1 + 3
        by ring, show 2 * (-e 0 - 1 - (-e 1 - 1)) + (e 0 - e 1 - 2) + -2 = e 1 - e 0 - 4 by ring,
        zs3 hH0 (e 1 - e 0 - 7) (-2) (e 1 - e 0 - 4) (-1)]; ring_nf; simp only [hc2]; ring
    · conv_lhs => rhs; rw [← sum_mul, mul_comm]
      rw [sum_congr rfl fun l₀ hl₀ ↦ by rw [rho1_ge he01 he12 (mem_Icc.mp hl₀).1
          (mem_Icc.mp hl₀).2], sum_xi_S0_lo h2u ϖ α he12 1 (Or.inl rfl) s,
        zs hH0 (-e 0 - 6) (-2) (-e 0 - 4)]; ring
  have hp7 : PT e s sw02 [S1, S02] = (-(KK e * fH F * X ^ (e 1 + 1) * H ^ (e 0 + e 1 - 5)) +
      KK e * fH F ^ 2 * H ^ (e 0 - 4) * (X ^ (e 0 + 1) * H ^ (e 0 + 1) + sLM F s e)) * sS F s e
      := by
    rw [d0_part_swap02 h2u ϖ α he0 he01 he12 s, icc_cons1 (by omega : -e 1 - 1 ≤ -e 0 - 1)]
    conv_lhs => rw [mul_add]
    rw [add_mul, add_mul]; congr 1
    · rw [min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), hbd1, show -(-e 1 - 1) = e 1 + 1 by ring,
        zpow_sq_eq hc2 (b := e 0 + 1) ⟨-m - 1, by omega⟩, zpow_add_one₀ hc0, show -2 * (-e 1 - 1) +
        (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1))) = e 0 + e 1 by ring, zs3 hH0 (e 0 + e 1 - 5) (-4)
        (e 0 + e 1) (-1)]; ring_nf; simp only [hc2]; ring
    · rw [sum_congr rfl fun l₀ hl₀ ↦ by
          rw [min_eq_right (by have := (mem_Icc.mp hl₀).1; omega), add_zero],
        sum_xi_S0_hi h2u ϖ α hlt he12 1 (Or.inl rfl) s, zs hH0 (e 0 - 4) (-4) (e 0)]; ring
  have hp8 : PT e s 1 [S2, S01] = fH F * X ^ (2 * e 0 + 2) * H ^ (e 1 - e 0 - 4) * UT e s +
      KK e * fH F ^ 2 * X ^ (2 * e 0 + 2) * H ^ (-e 0 - 4) * sLM F s e := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S2 S01 rfl (Or.inr rfl) (by decide), pi201,
      blockLowerBound_three_single 1 2 rfl e, prod_pair (by decide : (0 : Fin 3) ≠ 1), r01e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, hx0, hxi12 1 (Or.inl rfl), xi_prod_01,
      show -(e 2 + 1) = -e 2 - 1 by ring, icc_split1 (by omega : -e 2 - 1 ≤ -e 1)
        (by omega : -e 1 - 1 ≤ -e 0 - 2)]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul,
      Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat, prod_singleton]; congr 1
    · dsimp only [uT]; rw [uTail_def, mul_sum]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_
      rw [mem_Icc] at hl₀; rw [r2 l₀ hl₀.1 (by omega), min_eq_left (by omega : e 1 + l₀ ≤ 0),
        zpow_sq_eq hc2 (b := l₀) ⟨-e 0 - 1, by ring⟩, zs hX0 (-(3 * l₀ + (-e 0 - 1 - l₀) * 2))
        (2 * e 0 + 2) (-l₀), zs hH0 (2 * (-e 0 - 1 - l₀) + (e 0 + l₀ + (e 1 + l₀) + min
        (e 2 + l₀) 0) + -2) (e 1 - e 0 - 4) (min (e 2 + l₀) 0)]; ring
    · rw [← sum_mul, mul_comm _ (fH F), sum_congr rfl fun l₀ hl₀ ↦ by
        rw [rho2_ge he01 he12 (mem_Icc.mp hl₀).1 (mem_Icc.mp hl₀).2],
        sum_xi_S0_lo h2u ϖ α he12 2 (Or.inr rfl) s]; ring
  have hp9 : PT e s sw01 [S2, S01] = (fH F * H ^ (e 0 + e 1 - 2) * UT e s + KK e * fH F ^ 2 *
      H ^ (e 0 - 2) * (X ^ (e 0 + 1) * H ^ (e 0 + 1) + sLM F s e)) * sS F s e := by
    rw [d0_part_swap01 h2u ϖ α he0 he01 he12 s,
      icc_split1 (by omega : -e 2 - 1 ≤ -e 1) (by omega : -e 1 - 1 ≤ -e 0 - 1)]
    conv_lhs => rw [mul_add]
    rw [add_mul, add_mul]; congr 1
    · congr 1; dsimp only [uT]; rw [uTail_def, mul_assoc (fH F), mul_assoc (fH F)]; congr 1
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [mem_Icc] at hl₀
      rw [min_eq_left (by omega : e 1 + l₀ ≤ 0)]
      have hH : H ^ (-2 : ℤ) * H ^ (-2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0)) =
          H ^ (e 0 + e 1 - 2) * H ^ min (e 2 + l₀) 0 := by
        rw [← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; ring
      linear_combination (CN ^ l₀ * X ^ (-l₀) * XC e 2 l₀) * hH
    · rw [sum_congr rfl fun l₀ hl₀ ↦ by rw [min_eq_right (by have := (mem_Icc.mp hl₀).1; omega),
          min_eq_right (by have := (mem_Icc.mp hl₀).1; omega), add_zero, add_zero],
        sum_xi_S0_hi h2u ϖ α hlt he12 2 (Or.inr rfl) s, zs hH0 (e 0 - 2) (-2) (e 0)]; ring
  have hp4 : PT e s 1 [S12, S0] = -(X ^ (e 0 + e 1 + 2) * H ^ (-6 : ℤ) * (CN ^ (-e 1 - 1) *
      X ^ (e 1 + 1) * H ^ min (e 2 + (-e 1 - 1)) 0 * XC e 2 (-e 1 - 1))) + KK e * fH F ^ 2 *
      X ^ (e 0 + 1) * H ^ (-3 : ℤ) * sL2 F s e := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s S12 S0 rfl (Or.inl rfl)
        (Finset.mem_singleton_self 0), pi120, bl12, prod_singleton, r0, hx0,
      show -(e 1 + 1) = -e 1 - 1 by ring, icc_cons1 (by omega : -e 1 - 1 ≤ -e 0 - 2)]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul, Finset.card_singleton, Nat.cast_one,
      mul_one, prod_pair (by decide : (1 : Fin 3) ≠ 2)]; congr 1
    · rw [r12i (-e 1 - 1) le_rfl (by omega), min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0),
        show e 1 + (-e 1 - 1) = -1 by ring, hbd1, zs hX0 (-(3 * (-e 1 - 1) + (-e 0 - 1 -
          (-e 1 - 1)))) (e 0 + e 1 + 2) (e 1 + 1), zpow_sq_eq hc2 (b := -e 1 - 1)
          ⟨-m - 1, by omega⟩, show 2 * (-e 0 - 1 - (-e 1 - 1)) + (2 * (e 0 + (-e 1 - 1)) +
          2 * (-1) + min (e 2 + (-e 1 - 1)) 0) + -1 = -5 + min (e 2 + (-e 1 - 1)) 0 by ring,
        zpow_add₀ hH0, zs hH0 (-6) (-1) (-5)]; ring_nf; simp only [hc2, ha02]; ring
    · dsimp only [sL2]; rw [sLo_def, mul_sum, sum_filter]; refine sum_congr rfl fun l₀ hl₀ ↦ ?_
      rw [mem_Icc] at hl₀; rw [r12i l₀ (by omega) (by omega), min_eq_right (by omega),
        min_eq_right (by omega), xi12_of_ge h2u ϖ α he12 (Or.inl rfl) hl₀.1 (by omega),
        xi12_of_ge h2u ϖ α he12 (Or.inr rfl) hl₀.1 (by omega)]
      by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        rw [zpow_sq_eq hc2 (b := e 0 + 1) ⟨l₀ - e 0 - 1, by ring⟩, zpow_add_one₀ hc0,
          show X ^ (-(3 * l₀ + (-e 0 - 1 - l₀))) = X ^ (e 0 + 1) * (X ^ (-2 : ℤ)) ^ l₀ by
            rw [← zpow_mul, ← zpow_add₀ hX0]; congr 1; ring,
          show 2 * (-e 0 - 1 - l₀) + (2 * (e 0 + l₀) + 2 * 0 + 0) + -1 = (-3 : ℤ) by ring]
        ring_nf; simp only [hc4, ha03]; ring
      · simp [hp]
  have hp10 : PT e s 1 [S1, S2, S0] = -(KK e * fH F * X ^ (e 0 + e 1 + 2) * H ^ (e 1 - 6) *
      sLP F s e) + KK e * fH F ^ 2 * X ^ (e 0 + 1) * H ^ (-5 : ℤ) * sT F s e := by
    rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 1 2, pi12,
      icc_cons1 (by omega : -e 1 - 1 ≤ -e 0 - 2), mul_add]
    simp only [Nat.cast_one, show (-2 * (1 : ℤ)) = -2 by norm_num]; congr 1
    · rw [show max (-e 2 - 1) (-e 1 - 1 + 1) = -e 1 by omega, rho1_bd he01 he12, hbd1]
      trans H ^ (-2 : ℤ) * (-(CN ^ e 0 * X ^ (e 0 + e 1 + 2) * H ^ (e 1 - 4) * A0 ^ 2 *
          ∑ l₁ ∈ Icc (-e 1) (-e 0 - 2), CN ^ (l₁ - e 0) * X ^ (-l₁) * H ^ l₁ * XC e 2 l₁))
      · congr 1; rw [mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [mem_Icc] at hl₁; rw [rho2_ge he01 he12 hl₁.1 hl₁.2, zs hX0 (e 0 + 1 - (-e 1 - 1) - l₁)
          (e 0 + e 1 + 2) (-l₁), show -2 * e 0 - 2 - 2 * (-e 1 - 1) + (e 0 - e 1 - 2) + (e 0 + l₁)
          - 1 = e 1 - 3 + l₁ by ring, zpow_add₀ hH0, zs hH0 (e 1 - 4) (e 1 - 3) (-1), zpow_sq_eq
          hc2 (b := l₁) ⟨-m - 1, by omega⟩, show CN ^ l₁ = CN ^ e 0 * CN ^ (l₁ - e 0) by
          rw [← zpow_add₀ hc0]; congr 1; ring]; ring_nf; simp only [hc2]; ring
      · rw [sum_xi_S1_lo h2u ϖ α he12 2 (Or.inr rfl) s, ha02, zs hH0 (e 1 - 6) (-2) (e 1 - 4)]; ring
    · rw [sum_xi_tri_bulk_rho h2u ϖ α he01 he12 1 2 (Or.inl rfl) (Or.inr rfl) s,
        zs hH0 (-5) (-2) (-3)]; ring
  have hp11 := d0_even_hp11 h2u ϖ α he0 he01 he12 hlt hev s
  have hR' : UT e s = CN ^ e 0 * R * X ^ e 2 * X * H⁻¹ := by
    rw [hR, zpow_add_one₀ hX0, zpow_neg_one]; ring
  have hut : (CN ^ (-e 1 - 1) * X ^ (e 1 + 1) * H ^ min (e 2 + (-e 1 - 1)) 0 *
        XC e 2 (-e 1 - 1)) + ∑ l₀ ∈ Icc (-e 2 - 1) (-e 1 - 2), CN ^ l₀ * X ^ (-l₀) *
        H ^ min (e 2 + l₀) 0 * XC e 2 l₀ = CN ^ e 0 * R * X ^ e 2 * X * H⁻¹ := by
    rw [← hR']; dsimp only [uT]; rw [uTail_def, icc_snoc (by omega : -e 2 - 1 ≤ -e 1 - 1),
      show -e 1 - 1 - 1 = -e 1 - 2 by ring, show -(-e 1 - 1) = e 1 + 1 by ring]
  have hs11 := dm_mul_s11 hX0 hH0 he0
  rw [zpow_add₀ hX0, zpow_mul2_eq, zpow_ofNat, zs hH0 (-2 * e 0 - 2) (e 0 * (-2 : ℤ)) (-2),
    zpow_mul, ← mul_assoc] at hs11
  have hST := dm_mul_sTri hX0 hH0 (e 0) (e 1)
  rw [← zpow_neg_one X, ← zpow_neg_one H, zs hX0 (e 0 + 3) (e 0) 3, zpow_ofNat X 3,
    zs hH0 (-e 0 - 3) (-e 0) (-3), zpow_neg H (e 0), ← mul_assoc] at hST
  have halg := d0_even_lt_alg (c0 := CN ^ e 0) (a0 := A0) (R := R) (x1 := X ^ e 1) (x2 := X ^ e 2)
    hX0 hH0 (zpow_ne_zero _ hX0) (zpow_ne_zero _ hH0) (zpow_ne_zero _ hH0) hs11
    (sLo2_mul_eq hX0 hlt hev) (sLoM_mul_eq hX0 hH0 hlt hev) (sLoP_mul_eq hX0 hH0 hlt hev) hST
  rw [hp12, d0_part_swap12 h2u ϖ α he0 he01 he12 s, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hR']
  dsimp only [sS, sL2, sLM, sLP, sT, K0, fH]
  have hXq : Xq F s = X := rfl; have hHq : Hq F = H := rfl; simp only [hXq, hHq] at hut ⊢
  simp only [zsub_add, zpow_add₀ hX0, zpow_add₀ hH0, zpow_neg X, zpow_neg H, zpow_mul2_eq (x := X),
    zpow_mul2_eq (x := H), zpow_mul3_eq (x := X), zpow_ofNat X, zpow_ofNat H, pow_one] at halg hut ⊢
  linear_combination halg - (1 - X ^ 2 * (H ^ 2)⁻¹) * (1 - X ^ 2 * H ^ 2) *
    (X ^ e 0 * X ^ e 1 * X ^ 2 * (H ^ 6)⁻¹) * hut
end WithUnits

end DegreeThreeZeroEvenHelpers

section DegreeThreeZeroEvenMain

/-- Cleared-denominator form of Theorem 6.3 ($d = 0$, $e_0 + e_1$ even):
$(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_zero_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
        explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
        chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
        (chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) * (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) *
            (1 - q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
          chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s) * (1 - q ^ (-2 * s + 1)) *
            (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * (1 - q⁻¹) -
              q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s) * (1 - q ^ (-2 * s - 2)))) := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ); have hq : q ≠ 0 := q0
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := by rw [hX]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have hH0 : H ≠ 0 := by rw [hH]; exact cpow_half_ne_zero hq
  have hXq : Xq F s = X := hX.symm; have hHq : Hq F = H := hH.symm
  rcases cpow_d0_pref_even hq s hX hH (e 0) (e 1) (e 2) with
    ⟨⟨hqm1, hqp1, hqm2, hqinv⟩, ⟨hq_pref, hq_e01, hq_e10, hq_e20, hq_h01, hq_x01⟩⟩
  set c0 : ℂ := chiNegOne h2u ϖ ^ e 0
  set R : ℂ := chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1)
  have hR_ut : uTail h2u ϖ α e X H = c0 * R * X ^ (e 2 + 1) * H⁻¹ := by
    dsimp [c0, R]; rw [uTail_even h2u ϖ α he01 he12 hev,
      zpow_add_one₀ (chiNegOne_ne_zero h2u ϖ), chiUnit_neg, chiUnit_mul, zpow_neg_one]; ring
  rw [explicitSiegelSeriesChi_zero, explicitSiegelZeroChi_three_split h2u hψ ϖ α he01 he12 s,
    mul_left_comm ((1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)))
      (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3), hqm1, hqp1, hqm2, hqinv, hq_pref,
    hq_e01, hq_e10, hq_e20, hq_h01, hq_x01,
    mul_assoc (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3),
    mul_assoc (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3)]; congr 1
  by_cases h01 : e 0 = e 1
  · have hs11 := dm_mul_s11 hX0 hH0 he0
    rw [zpow_add₀ hX0, zpow_mul2_eq, zpow_ofNat, zs hH0 (-2 * e 0 - 2) (e 0 * (-2 : ℤ)) (-2),
      zpow_mul, ← mul_assoc] at hs11
    rw [d0_sum_even_of_eq h2u ϖ α he0 he01 he12 h01 hev s]
    dsimp only [uT, sS, fH, cN]; rw [hXq, hHq, hR_ut]
    have halg := d0_even_eq_alg (c0 := c0) (R := R) (x0 := X ^ e 0) (x2 := X ^ e 2)
      (y0 := H ^ e 0) hH0 (zpow_ne_zero _ hX0) (zpow_ne_zero _ hH0) hs11
    simp only [show e 1 - e 0 = 0 by omega, zpow_zero, mul_one, show e 0 + e 1 = 2 * e 0 by omega]
    simp only [zsub_add, zpow_add₀ hX0, zpow_add₀ hH0, zpow_neg X, zpow_neg H,
      zpow_mul2_eq (x := X), zpow_mul2_eq (x := H), zpow_ofNat X, zpow_ofNat H, pow_one] at halg ⊢
    linear_combination halg
  · have hd := d0_even_lt_mul h2u ϖ α he0 he01 he12 (lt_of_le_of_ne he01 h01) hev s R
      (by dsimp only [uT]; rw [hXq, hHq, zpow_neg_one]; exact hR_ut)
    dsimp only [fH, cN, aU] at hd; rw [hXq, hHq] at hd; rw [hd]
    simp only [zsub_add, zpow_add₀ hX0, zpow_add₀ hH0, zpow_neg X, zpow_neg H,
      zpow_mul2_eq (x := H), zpow_ofNat X, zpow_ofNat H]; ring

/-- **Theorem 6.3 ($d = 0$, $e_0 + e_1$ even):** explicit evaluation of
$\mathrm{Wh}_{3, 0}(B, s)^\chi = S_{3, 0}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_even_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hev : Even (e 0 + e 1)) (s : ℂ) (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2) =
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) * (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s) * (1 - q ^ (-2 * s + 1)) *
              (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * (1 - q⁻¹) -
                q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s) * (1 - q ^ (-2 * s - 2))))) := by
  dsimp only; have hmul := explicitSiegelSeriesChi_three_even_zero_mul h2u hψ ϖ α e he0 he01 he12
    hev s
  dsimp only at hmul; rw [← mul_inv]; apply mul_left_cancel₀ (mul_ne_zero hqm hqp)
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hqm hqp), one_mul, hmul]

end DegreeThreeZeroEvenMain

end Papers.arxiv_2302_04429

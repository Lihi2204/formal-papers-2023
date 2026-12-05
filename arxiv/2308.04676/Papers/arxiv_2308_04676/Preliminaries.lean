module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.SequenceCorrelation
public import Papers.arxiv_2308_04676.SequenceBounds
public import Papers.arxiv_2308_04676.ExtendedBoolean

/-!
# Set-Size Bounds and Block-Shift Lemmas (`arXiv:2308.04676v1`, Sections 2–3)

This module formalizes the set-size upper bounds from Section 2, shared binary/character involution
helpers, and the base-$q$ block-shift and digit-support lemmas from Section 3 of Hongyang Xiao and
Xiwang Cao, *"New Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code
Sets Based on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.mocs_upper_bound`, `Papers.arxiv_2308_04676.mocs_eq_ccc_iff`:
  Suehiro–Hatori bound $M \le N$ for $(M, N, L)$-MOCSs and equivalence with $(N, N, L)$-CCCs when
  $M = N$.
* `Papers.arxiv_2308_04676.IsOptimalZCCS`, `Papers.arxiv_2308_04676.not_zccs_floor_bound`,
  `Papers.arxiv_2308_04676.zccs_shift_upper_bound`,
  `Papers.arxiv_2308_04676.zccs_div_add_upper_bound`,
  `Papers.arxiv_2308_04676.zccs_upper_bound_of_eq`,
  `Papers.arxiv_2308_04676.zccs_upper_bound_of_one`,
  `Papers.arxiv_2308_04676.zccs_upper_bound_of_subcarrier_one`,
  `Papers.arxiv_2308_04676.zccs_upper_bound_of_two_dvd`: optimality predicate, counterexample to
  the unrestricted floor bound when $Z \nmid L$, general shift bound $M Z \le N (L + Z - 1)$, and
  exact divisibility specializations.
* `Papers.arxiv_2308_04676.shift_mem_block`,
  `Papers.arxiv_2308_04676.digit_eq_zero_above_block`: preservation of base-$q$ blocks under
  low-coordinate modular digit shifts and vanishing of non-support digits above a block.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Sections 2–3):
  - Lemma 2.4 (lines 145–147): `mocs_upper_bound`, `mocs_eq_ccc_iff`.
  - Lemma 2.5 (`\label{15}`, lines 149–152): `IsOptimalZCCS`, `isOptimalZCCS_def`,
    `isOptimalZCCS_iff`, `not_zccs_floor_bound`, `zccs_shift_upper_bound`,
    `zccs_div_add_upper_bound`, `zccs_upper_bound_of_eq`, `zccs_upper_bound_of_one`,
    `zccs_upper_bound_of_subcarrier_one`, `zccs_upper_bound_of_two_dvd`.
  - Lemma 3.2 (`\label{5}`, lines 178–187): `shift_mem_block`.
  - Lemma 3.3 (`\label{lem2}`, lines 189–195): `digit_eq_zero_above_block`.

## Formalization Notes

* Lemma 2.5 states $M \le N \lfloor L / Z \rfloor$ for arbitrary $(M, N, L, Z)$-ZCCSs
  without a divisibility condition; when $Z \nmid L$, the senary $(3, 2, 3, 2)$-ZCCS
  `zccsWitnessThreeTwoThreeTwo` satisfies $M = 3 > 2 = N \lfloor L / Z \rfloor$
  (`not_zccs_floor_bound`), while $M Z \le N (L + Z - 1)$ holds unconditionally
  (`zccs_shift_upper_bound`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

/-! ### Section 2: Set-Size Bounds for MOCSs and ZCCSs -/

section Section2Bounds

/-- Suehiro–Hatori bound: any $(M, N, L)$-MOCS with $N \ge 1$ and $L \ge 1$ satisfies
$M \le N$. -/
theorem mocs_upper_bound {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsMOCS q M N L S) :
    M ≤ N :=
  mocs_card_le hN hL hS

/-- An $(N, N, L)$-MOCS (`q ≥ 1`) is equivalently a Complete Complementary Code
(`IsCCC q N L S`). -/
theorem mocs_eq_ccc_iff {q N L : ℕ} [NeZero q] (S : Fin N → Fin N → Fin L → ZMod q) :
    IsMOCS q N N L S ↔ IsCCC q N L S :=
  isCCC_iff.symm

/-- A $Z$-complementary code set $(M, N, L, Z)$-ZCCS (`q ≥ 1`) is optimal when
$M = N \lfloor L / Z \rfloor$. -/
def IsOptimalZCCS (q M N L Z : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  IsZCCS q M N L Z S ∧ M = N * (L / Z)

/-- Definitional unfolding equation for `IsOptimalZCCS`. -/
theorem isOptimalZCCS_def (q M N L Z : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) :
    IsOptimalZCCS q M N L Z S = (IsZCCS q M N L Z S ∧ M = N * (L / Z)) := by
  unfold IsOptimalZCCS
  rfl

/-- Equivalence characterizing `IsOptimalZCCS`. -/
@[grind =]
theorem isOptimalZCCS_iff {q M N L Z : ℕ} [NeZero q] {S : Fin M → Fin N → Fin L → ZMod q} :
    IsOptimalZCCS q M N L Z S ↔ IsZCCS q M N L Z S ∧ M = N * (L / Z) := by
  rw [isOptimalZCCS_def]

/-- Negation of the unrestricted floor inequality $M \le N \lfloor L / Z \rfloor$ for general
aperiodic ZCCSs when $Z \nmid L$, witnessed by `zccsWitnessThreeTwoThreeTwo`
with $(q, M, N, L, Z) = (6, 3, 2, 3, 2)$. -/
theorem not_zccs_floor_bound :
    ¬ (∀ (q M N L Z : ℕ) [NeZero q], 2 ≤ q → 1 ≤ M → 1 ≤ N → 1 ≤ Z → Z ≤ L →
      ∀ S : Fin M → Fin N → Fin L → ZMod q,
        IsZCCS q M N L Z S → M ≤ N * (L / Z)) := by
  intro h
  have hle := h 6 3 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    zccsWitnessThreeTwoThreeTwo
    isZCCS_zccsWitnessThreeTwoThreeTwo
  exact not_le_mul_div_zccsWitnessThreeTwoThreeTwo hle

/-- General shift-embedding upper bound: every $(M, N, L, Z)$-ZCCS with $N \ge 1$ and
$1 \le Z \le L$ satisfies $M Z \le N (L + Z - 1)$. -/
theorem zccs_shift_upper_bound {q M N L Z : ℕ} [NeZero q] (hN : 1 ≤ N) (hZ : 1 ≤ Z)
    (hZL : Z ≤ L) {S : Fin M → Fin N → Fin L → ZMod q}
    (hS : IsZCCS q M N L Z S) :
    M * Z ≤ N * (L + Z - 1) :=
  zccs_card_mul_le hN hZ hZL hS

/-- Integer-division upper bound: every $(M, N, L, Z)$-ZCCS with $N \ge 1$ and $1 \le Z \le L$
satisfies $M \le \lfloor N (L + Z - 1) / Z \rfloor$. -/
theorem zccs_div_add_upper_bound {q M N L Z : ℕ} [NeZero q] (hN : 1 ≤ N) (hZ : 1 ≤ Z)
    (hZL : Z ≤ L) {S : Fin M → Fin N → Fin L → ZMod q}
    (hS : IsZCCS q M N L Z S) :
    M ≤ N * (L + Z - 1) / Z :=
  zccs_card_le_div_add hN hZ hZL hS

/-- Full-length zero-correlation-zone bound: every $(M, N, L, L)$-ZCCS with $N, L \ge 1$ satisfies
$M \le N$. -/
theorem zccs_upper_bound_of_eq {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L L S) :
    M ≤ N :=
  zccs_card_le_of_eq hN hL hS

/-- Unit zero-correlation-zone bound: every $(M, N, L, 1)$-ZCCS with $N, L \ge 1$ satisfies
$M \le N L$. -/
theorem zccs_upper_bound_of_one {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L 1 S) :
    M ≤ N * L :=
  zccs_card_le_of_one hN hL hS

/-- Single-subcarrier divisibility bound: when $N = 1$ and $Z \mid L$, every $(M, 1, L, Z)$-ZCCS
with $Z, L \ge 1$ satisfies $M \le L / Z$. -/
theorem zccs_upper_bound_of_subcarrier_one {q M L Z : ℕ} [NeZero q] (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hdvd : Z ∣ L) {S : Fin M → Fin 1 → Fin L → ZMod q}
    (hS : IsZCCS q M 1 L Z S) :
    M ≤ L / Z :=
  zccs_card_le_of_subcarrier_one hZ hL hdvd hS

/-- Even-length bound for $Z = 2$: when $2 \mid L$, every $(M, N, L, 2)$-ZCCS with $N, L \ge 1$
satisfies $M \le N (L / 2)$. -/
theorem zccs_upper_bound_of_two_dvd {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hdvd : 2 ∣ L) {S : Fin M → Fin N → Fin L → ZMod q}
    (hS : IsZCCS q M N L 2 S) :
    M ≤ N * (L / 2) :=
  zccs_card_le_of_two_dvd hN hL hdvd hS

end Section2Bounds

/-! ### Shared Binary and Involution Helpers -/

section SharedHelpers

/-- Embeds a binary digit `b : ZMod 2` into `ZMod q` via its least nonnegative representative
`0` or `1`. -/
def bitZMod (q : ℕ) (b : ZMod 2) : ZMod q :=
  (b.val : ZMod q)

/-- Definitional unfolding equation for `bitZMod`. -/
theorem bitZMod_def (q : ℕ) (b : ZMod 2) : bitZMod q b = (b.val : ZMod q) := rfl

/-- Sequence of length `L` generated by evaluating an $m$-variable function
`f : (Fin m → ZMod q) → ZMod q` on the binary digits `{0, 1}^m` of each index `i < L`. -/
def gbfSeq (q m L : ℕ) (f : ExtendedBooleanFun q m) : Fin L → ZMod q :=
  fun i ↦ f (fun s ↦ bitZMod q (qDigits 2 m i.val s))

/-- Definitional unfolding equation for `gbfSeq`. -/
theorem gbfSeq_def (q m L : ℕ) (f : ExtendedBooleanFun q m) :
    gbfSeq q m L f =
      fun i : Fin L ↦ f (fun s ↦ bitZMod q (qDigits 2 m i.val s)) := rfl

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Bit-flip product identity over even `ZMod (2 * r)`:
`r * ((c + 1 - c) * (b₁ - b₂)) = r` whenever `b₁ ≠ b₂` in `ZMod 2`. -/
theorem half_mul_bit_flip {r : ℕ} (c : ZMod 2) {b₁ b₂ : ZMod 2} (hne : b₁ ≠ b₂) :
    ((r : ZMod (2 * r)) *
      ((bitZMod (2 * r) (c + 1) - bitZMod (2 * r) c) *
        (bitZMod (2 * r) b₁ - bitZMod (2 * r) b₂))) =
      (r : ZMod (2 * r)) := by
  have hneg_r : -(r : ZMod (2 * r)) = (r : ZMod (2 * r)) := by
    symm
    apply eq_neg_of_add_eq_zero_left
    have h2r : (r : ZMod (2 * r)) + (r : ZMod (2 * r)) = ((2 * r : ℕ) : ZMod (2 * r)) := by
      push_cast
      ring
    rw [h2r, ZMod.natCast_self]
  have h01 : (0 + 1 : ZMod 2) = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hb0 : bitZMod (2 * r) 0 = 0 := by
    rw [bitZMod_def, ZMod.val_zero, Nat.cast_zero]
  have hb1 : bitZMod (2 * r) 1 = 1 := by
    rw [bitZMod_def, ZMod.val_one, Nat.cast_one]
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
  · exact absurd rfl hne
  · rw [h01, hb0, hb1]
    ring_nf
    exact hneg_r
  · rw [h01, hb0, hb1]
    ring
  · exact absurd rfl hne
  · exact absurd rfl hne
  · rw [h11, hb0, hb1]
    ring
  · rw [h11, hb0, hb1]
    ring_nf
    exact hneg_r
  · exact absurd rfl hne

/-- Half-order phase character `phaseChar (2 * r) r = -1` for `1 ≤ r`. -/
theorem phaseChar_half_eq_neg_one {r : ℕ} (hr : 1 ≤ r) :
    @phaseChar (2 * r) ⟨by omega⟩ (r : ZMod (2 * r)) = -1 := by
  have : NeZero (2 * r) := ⟨by omega⟩
  change phaseChar (2 * r) (r : ZMod (2 * r)) = -1
  rw [phaseChar_def]
  have hlt : r < 2 * r := by omega
  rw [ZMod.val_natCast_of_lt hlt]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (2 * Real.pi * Complex.I * (r : ℝ) / ((2 * r : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    push_cast
    field_simp [hr0]
  rw [harg, Complex.exp_pi_mul_I]

/-- A finite sum over `S` vanishes whenever `σ : α → α` is a sign-reversing involution on `S`. -/
theorem sum_eq_zero_of_involution {α : Type*} (S : Finset α) (f : α → ℂ)
    (σ : α → α) (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x)
    (hneg : ∀ x ∈ S, f (σ x) = -f x) :
    ∑ x ∈ S, f x = 0 := by
  have hbij : ∑ x ∈ S, f x = ∑ x ∈ S, f (σ x) :=
    Finset.sum_bij' (fun x _ ↦ σ x) (fun x _ ↦ σ x) hmem hmem hinv hinv
      (fun x hx ↦ congrArg f (hinv x hx).symm)
  have hneg_sum : ∑ x ∈ S, f x = -∑ x ∈ S, f x := by
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  have h2 : (2 : ℂ) * (∑ x ∈ S, f x) = 0 := by
    calc
      (2 : ℂ) * (∑ x ∈ S, f x) = (∑ x ∈ S, f x) + (∑ x ∈ S, f x) := by ring
      _ = (∑ x ∈ S, f x) + -(∑ x ∈ S, f x) := by conv_lhs => rhs; rw [hneg_sum]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end SharedHelpers

/-! ### Section 3 Block-Shift and Support Lemmas -/

section Section3Lemmas

private lemma blockBase_dvd {q m r : ℕ} (h : Fin r ↪ Fin m) (u : Fin r)
    (hu : ∀ l : Fin r, (h u).val ≤ (h l).val) (a : Fin r → ℕ) :
    q ^ ((h u).val + 1) ∣
      (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) := by
  refine Finset.dvd_sum fun l _ ↦ ?_
  split_ifs with hlu
  · refine dvd_mul_of_dvd_right (Nat.pow_dvd_pow q ?_) _
    have hne : h l ≠ h u := fun heq ↦ hlu (h.injective heq)
    have hlt : (h u).val < (h l).val :=
      lt_of_le_of_ne (hu l) (fun heq ↦ hne (Fin.ext heq.symm))
    omega
  · exact dvd_zero _

private lemma sum_pred_mul_pow_range {q K : ℕ} (hq : 1 ≤ q) :
    (∑ s ∈ Finset.range K, (q - 1) * q ^ s) + 1 = q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hmul : (q - 1) * q ^ K + q ^ K = q ^ K * q := by
      calc
        (q - 1) * q ^ K + q ^ K = (q - 1) * q ^ K + 1 * q ^ K := by rw [one_mul]
        _ = (q - 1 + 1) * q ^ K := by rw [← add_mul]
        _ = q * q ^ K := by rw [Nat.sub_add_cancel hq]
        _ = q ^ K * q := mul_comm _ _
    linarith

private lemma blockBase_add_le {q m r : ℕ} (hq : 1 ≤ q) (h : Fin r ↪ Fin m) (u : Fin r)
    (hu : ∀ l : Fin r, (h u).val ≤ (h l).val) (a : Fin r → ℕ)
    (ha : ∀ l : Fin r, l ≠ u → a l < q) :
    (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) + q ^ ((h u).val + 1) ≤
      q ^ m := by
  have hm_ge : (h u).val + 1 ≤ m := (h u).isLt
  let S_hi := (Finset.range m).filter (fun s ↦ (h u).val + 1 ≤ s)
  have hsum_le : (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) ≤
      ∑ s ∈ S_hi, (q - 1) * q ^ s := by
    have h1 : (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) =
        ∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u),
          a l * q ^ (h l).val := by
      rw [Finset.sum_filter]
    have h2 : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u),
          a l * q ^ (h l).val) ≤
        ∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u),
          (q - 1) * q ^ (h l).val := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [Finset.mem_filter] at hl
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (ha l hl.2))
    have h3 : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u),
          (q - 1) * q ^ (h l).val) ≤
        ∑ s ∈ S_hi, (q - 1) * q ^ s := by
      let f : Fin r ↪ ℕ := ⟨fun l ↦ (h l).val, fun l₁ l₂ heq ↦ h.injective (Fin.ext heq)⟩
      have himg : ((Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u)).map f ⊆ S_hi := by
        intro s hs
        rw [Finset.mem_map] at hs
        rcases hs with ⟨l, hl, rfl⟩
        rw [Finset.mem_filter] at hl
        rw [Finset.mem_filter, Finset.mem_range]
        have hlt : (h u).val < (h l).val :=
          lt_of_le_of_ne (hu l) (fun heq ↦ hl.2 (h.injective (Fin.ext heq.symm)))
        exact ⟨(h l).isLt, Nat.succ_le_of_lt hlt⟩
      have hmap_sum : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u),
            (q - 1) * q ^ (h l).val) =
          ∑ s ∈ ((Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u)).map f,
            (q - 1) * q ^ s := by
        rw [Finset.sum_map]
        rfl
      rw [hmap_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ Nat.zero_le _)
    exact le_trans (le_of_eq h1) (le_trans h2 h3)
  have hgeom : (∑ s ∈ S_hi, (q - 1) * q ^ s) + q ^ ((h u).val + 1) = q ^ m := by
    have hsplit_range : Finset.range m =
        Finset.range ((h u).val + 1) ∪ S_hi := by
      have hu_lt : (h u).val < m := (h u).isLt
      dsimp only [S_hi]
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hdisj : Disjoint (Finset.range ((h u).val + 1)) S_hi := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_range] at hs1
      rw [Finset.mem_filter] at hs2
      omega
    have htot := sum_pred_mul_pow_range (q := q) (K := m) hq
    have hlo := sum_pred_mul_pow_range (q := q) (K := (h u).val + 1) hq
    rw [hsplit_range, Finset.sum_union hdisj] at htot
    linarith
  omega

/-- **Block-preservation under single-digit shift**: For $q \ge 2$, an injection
$h \colon \mathrm{Fin}\,r \hookrightarrow \mathrm{Fin}\,m$ whose minimum image value is $h(u)$,
and digits $a_l \in \{1, \dots, q - 1\}$ ($l \neq u$), if $i$ lies in the base-$q$ block
$\sum_{l \neq u} a_l q^{h(l)} \le i \le \sum_{l \neq u} a_l q^{h(l)} + q^{h(u) + 1} - 1$, then
for any coordinate $k \le h(u)$ and any $t \in \mathbb{Z}/q\mathbb{Z}$, the single-digit shifted
integer $i^{(t)}$ remains in the same block. -/
theorem shift_mem_block {q m r : ℕ} (hq : 2 ≤ q)
    (h : Fin r ↪ Fin m) (u : Fin r) (hu : ∀ l : Fin r, (h u).val ≤ (h l).val)
    (a : Fin r → ℕ) (ha : ∀ l : Fin r, l ≠ u → 0 < a l ∧ a l < q)
    (i : ℕ)
    (hi_ge : (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) ≤ i)
    (hi_le : i ≤ (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) +
      q ^ ((h u).val + 1) - 1)
    (k : Fin m) (hk : k.val ≤ (h u).val) (t : ZMod q) :
    (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) ≤
      qShiftDigit q m i k t ∧
    qShiftDigit q m i k t ≤
      (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) + q ^ ((h u).val + 1) - 1 := by
  let B := ∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0
  have hdvd : q ^ ((h u).val + 1) ∣ B := blockBase_dvd h u hu a
  have hBm : B + q ^ ((h u).val + 1) ≤ q ^ m :=
    blockBase_add_le (by omega) h u hu a (fun l hl ↦ (ha l hl).2)
  have hpow_pos : 0 < q ^ ((h u).val + 1) := pow_pos (by omega) _
  have hiB : i < B + q ^ ((h u).val + 1) := by omega
  have hmem := qShiftDigit_mem_Ico (by omega) hi_ge hiB hBm hdvd k
    (by omega) t
  exact ⟨hmem.1, by omega⟩

private lemma qDigit_blockBase {q m r : ℕ} (hq : 2 ≤ q) (h : Fin r ↪ Fin m) (u : Fin r)
    (a : Fin r → ℕ) (ha : ∀ l : Fin r, l ≠ u → a l < q) (k : ℕ) :
    let B := ∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0
    (∀ l₀ : Fin r, l₀ ≠ u → (h l₀).val = k →
      qDigit q B k = (a l₀ : ZMod q)) ∧
    ((∀ l : Fin r, l ≠ u → (h l).val ≠ k) →
      qDigit q B k = 0) := by
  intro B
  let B_lo := ∑ l : Fin r, if l ≠ u ∧ (h l).val < k then a l * q ^ (h l).val else 0
  let B_mid := ∑ l : Fin r, if l ≠ u ∧ (h l).val = k then a l * q ^ (h l).val else 0
  let B_hi := ∑ l : Fin r, if l ≠ u ∧ k < (h l).val then a l * q ^ (h l).val else 0
  have hB_split : B = B_hi + B_mid + B_lo := by
    dsimp only [B, B_hi, B_mid, B_lo]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlu : l ≠ u
    · rcases lt_trichotomy (h l).val k with hlt | heq | hgt
      · have h1 : ¬ (l ≠ u ∧ k < (h l).val) := by omega
        have h2 : ¬ (l ≠ u ∧ (h l).val = k) := by omega
        have h3 : l ≠ u ∧ (h l).val < k := ⟨hlu, hlt⟩
        rw [ite_eq_left hlu, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add]
      · have h1 : ¬ (l ≠ u ∧ k < (h l).val) := by omega
        have h2 : l ≠ u ∧ (h l).val = k := ⟨hlu, heq⟩
        have h3 : ¬ (l ≠ u ∧ (h l).val < k) := by omega
        rw [ite_eq_left hlu, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
      · have h1 : l ≠ u ∧ k < (h l).val := ⟨hlu, hgt⟩
        have h2 : ¬ (l ≠ u ∧ (h l).val = k) := by omega
        have h3 : ¬ (l ≠ u ∧ (h l).val < k) := by omega
        rw [ite_eq_left hlu, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    · have h1 : ¬ (l ≠ u ∧ k < (h l).val) := fun x ↦ hlu x.1
      have h2 : ¬ (l ≠ u ∧ (h l).val = k) := fun x ↦ hlu x.1
      have h3 : ¬ (l ≠ u ∧ (h l).val < k) := fun x ↦ hlu x.1
      rw [ite_eq_right hlu, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
  have hBlo_lt : B_lo < q ^ k := by
    have h1 : B_lo = ∑ l ∈ (Finset.univ : Finset (Fin r)).filter
        (fun l ↦ l ≠ u ∧ (h l).val < k), a l * q ^ (h l).val := by
      dsimp only [B_lo]
      rw [Finset.sum_filter]
    have h2 : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k),
          a l * q ^ (h l).val) ≤
        ∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k),
          (q - 1) * q ^ (h l).val := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [Finset.mem_filter] at hl
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (ha l hl.2.1))
    let f : Fin r ↪ ℕ := ⟨fun l ↦ (h l).val, fun l₁ l₂ heq ↦ h.injective (Fin.ext heq)⟩
    have himg : ((Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k)).map f ⊆
        Finset.range k := by
      intro s hs
      rw [Finset.mem_map] at hs
      rcases hs with ⟨l, hl, rfl⟩
      rw [Finset.mem_filter] at hl
      exact Finset.mem_range.mpr hl.2.2
    have h3 : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k),
          (q - 1) * q ^ (h l).val) ≤
        ∑ s ∈ Finset.range k, (q - 1) * q ^ s := by
      have hmap : (∑ l ∈ (Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k),
            (q - 1) * q ^ (h l).val) =
          ∑ s ∈ ((Finset.univ : Finset (Fin r)).filter (fun l ↦ l ≠ u ∧ (h l).val < k)).map f,
            (q - 1) * q ^ s := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ Nat.zero_le _)
    have hgeom := sum_pred_mul_pow_range (q := q) (K := k) (by omega)
    omega
  have hdvd_hi : q ^ (k + 1) ∣ B_hi := by
    refine Finset.dvd_sum fun l _ ↦ ?_
    split_ifs with hl
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q hl.2) _
    · exact dvd_zero _
  rcases hdvd_hi with ⟨C, hC⟩
  constructor
  · intro l₀ hl₀ hk₀
    have hBmid_eq : B_mid = a l₀ * q ^ k := by
      have h1 : B_mid = ∑ l : Fin r, if l = l₀ then a l₀ * q ^ k else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hll₀ : l = l₀
        · subst hll₀
          rw [ite_eq_left ⟨hl₀, hk₀⟩, ite_eq_left rfl, hk₀]
        · have hnot : ¬ (l ≠ u ∧ (h l).val = k) := by
            rintro ⟨_, hval⟩
            exact hll₀ (h.injective (Fin.ext (hval.trans hk₀.symm)))
          rw [ite_eq_right hnot, ite_eq_right hll₀]
      rw [h1]
      simp [Finset.sum_ite_eq']
    have hB_eq : B = B_lo + (C * q + a l₀) * q ^ k := by
      rw [hB_split, hC, hBmid_eq, pow_succ']
      ring
    have hpos : 0 < q ^ k := pow_pos (by omega) k
    rw [hB_eq, qDigit_def, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hBlo_lt, zero_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_add]
  · intro hnone
    have hBmid_eq : B_mid = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hnot : ¬ (l ≠ u ∧ (h l).val = k) := fun ⟨hl1, hl2⟩ ↦ hnone l hl1 hl2
      exact ite_eq_right hnot
    have hB_eq : B = B_lo + (C * q) * q ^ k := by
      rw [hB_split, hC, hBmid_eq, add_zero, pow_succ']
      ring
    have hpos : 0 < q ^ k := pow_pos (by omega) k
    rw [hB_eq, qDigit_def, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hBlo_lt, zero_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- **Vanishing of non-support digits above a block**: Under the setup of `shift_mem_block`,
if $i \le \sum_{l \neq u} a_l q^{h(l)} + q^{h(u) + 1} - 1$ and $i_{h(l)} = a_l$ for all
$l \neq u$, then $i_s = 0$ for every coordinate $s \ge h(u) + 1$ outside
$\{h(l) \mid l \neq u\}$. -/
theorem digit_eq_zero_above_block {q m r : ℕ} (hq : 2 ≤ q)
    (h : Fin r ↪ Fin m) (u : Fin r) (hu : ∀ l : Fin r, (h u).val ≤ (h l).val)
    (a : Fin r → ℕ) (ha : ∀ l : Fin r, l ≠ u → 0 < a l ∧ a l < q)
    (i : ℕ)
    (hi_le : i ≤ (∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0) +
      q ^ ((h u).val + 1) - 1)
    (hdig : ∀ l : Fin r, l ≠ u → qDigit q i (h l).val = (a l : ZMod q))
    (s : Fin m) (hs_gt : (h u).val + 1 ≤ s.val) (hs_ne : ∀ l : Fin r, l ≠ u → s ≠ h l) :
    qDigit q i s.val = 0 := by
  let B := ∑ l : Fin r, if l ≠ u then a l * q ^ (h l).val else 0
  have hdvd : q ^ ((h u).val + 1) ∣ B := blockBase_dvd h u hu a
  have hpow_pos : 0 < q ^ ((h u).val + 1) := pow_pos (by omega) _
  have hi_lt : i < B + q ^ ((h u).val + 1) := by omega
  have hBs : qDigit q B s.val = 0 :=
    (qDigit_blockBase hq h u a (fun l hl ↦ (ha l hl).2) s.val).2
      (fun l hl heq ↦ hs_ne l hl (Fin.ext heq.symm))
  have hmatch : ∀ k : ℕ, (h u).val + 1 ≤ k →
      qDigit q B k ≠ 0 →
      qDigit q i k = qDigit q B k := by
    intro k _ hBk
    by_cases hex : ∃ l₀ : Fin r, l₀ ≠ u ∧ (h l₀).val = k
    · rcases hex with ⟨l₀, hl₀, hk₀⟩
      rw [(qDigit_blockBase hq h u a (fun l hl ↦ (ha l hl).2) k).1 l₀ hl₀ hk₀,
        ← hk₀, hdig l₀ hl₀]
    · push Not at hex
      exact absurd ((qDigit_blockBase hq h u a (fun l hl ↦ (ha l hl).2) k).2 hex) hBk
  exact qDigit_eq_zero_of_lt_add_pow (by omega) hdvd hi_lt hmatch hs_gt hBs

end Section3Lemmas

end Papers.arxiv_2308_04676

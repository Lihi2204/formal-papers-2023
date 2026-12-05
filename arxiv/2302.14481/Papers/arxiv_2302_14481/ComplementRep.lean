module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.PeriodicDT

/-!
# Dumont–Thomas Complement Numeration Systems, Quotients, and Recurrence

Formalization of Definition 4.3, Definition 4.7, and Lemma 4.9 of Labbé–Lepšová
(`arXiv:2302.14481`):

* The Dumont–Thomas complement representation `repWithPeriod` (general period `p`) and `rep`
  (canonical minimal period, Definition 4.3), together with its `\tail` characterization `(4.5)`.
* The `u`-quotient `uQuotientWithPeriod` / `uQuotient` and `u`-remainder
  `uRemainderWithPeriod` / `uRemainder` (Definition 4.7), strict decrease `|q| < |n|`, and
  identification with Euclidean division for `d`-uniform substitutions.
* The recurrence relations `u_n = η^p(u_q)[r]` and
  `\rep_u(n) = \rep_u(q) \odot \tail_{\eta,p,u_q}(r)` (Lemma 4.9).

## Source correspondence

Corresponds to `main.tex` Section 4 (second half):
* Definition 4.3 (`def:rep-not-prolongable`, L1141–1181), Equation (4.5), & Remarks 4.4–4.5
  (L1183–1209): `repWithPeriod`, `rep`, `repWithPeriod_head_and_length`,
  `repWithPeriod_eq_cons_tail_pos`, `repWithPeriod_eq_cons_tail_neg`, `rep_eq_cons_tail_pos`,
  `rep_eq_cons_tail_neg`.
* Definition 4.7 (`def:quotient-p`, L1320–1358) & Remark 4.8: `uQuotientWithPeriod`,
  `uRemainderWithPeriod`, `uQuotient`, `uRemainder`, `uQuotientWithPeriod_props`,
  `uQuotient_props`, `uQuotientWithPeriod_of_isUniform`.
* Lemma 4.9 (`lem:rep_recurrence-p`, L1360–1438): `repWithPeriod_recurrence`, `rep_recurrence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section DecompAndHelpers

variable {A : Type*}

private lemma isLetterAdmissibleSeq_slice_top_add {η : WordMorphism A} {a : A} {k p : ℕ}
    (hpk : p ≤ k) {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq a (fun j : Fin (k - p) ↦ seq ⟨p + j.1, by omega⟩) := by
  have h := isLetterAdmissibleSeq_slice_top (m := k - p) (by omega) hseq
  simpa [show k - (k - p) = p by omega] using h

private lemma admissibleLengthSum_eq_zero_of_eq {η : WordMorphism A} {k p : ℕ}
    (hkp : k = p) (f : Fin (k - p) → List A × A) : η.admissibleLengthSum f = 0 := by
  have h0 : k - p = 0 := by omega
  revert f
  rw [h0]
  intro f
  exact admissibleLengthSum_zero η f

/-- The unique admissible decomposition `(k, seq)` of `n` relative to a two-sided periodic
point `u` of period `p` for `n ≥ 1` and `n ≤ -2`. -/
noncomputable def repDecompWithPeriod {η : WordMorphism A} {u : ℤ → A} (p : ℕ)
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ)
    (_hn0 : n ≠ 0) (_hn1 : n ≠ -1) : Σ k : ℕ, Fin k → List A × A := by
  classical
  exact if hn : 1 ≤ n then
    (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
      (by omega : 1 ≤ n.toNat)).choose
  else
    (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
      (by omega : n ≤ -2)).choose

private lemma repDecompWithPeriod_eq_pos {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    repDecompWithPeriod p hu hseed n hn0 hn1 =
      (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
        (by omega : 1 ≤ n.toNat)).choose := by
  classical
  unfold repDecompWithPeriod
  simp only [hn, ↓reduceDIte]

private lemma repDecompWithPeriod_eq_neg {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    repDecompWithPeriod p hu hseed n hn0 hn1 =
      (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
        (by omega : n ≤ -2)).choose := by
  classical
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  unfold repDecompWithPeriod
  simp only [hnot, ↓reduceDIte]

/-- Specification of `repDecompWithPeriod` for `n ≥ 1`. -/
theorem repDecompWithPeriod_spec_pos {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n) :
    let d := repDecompWithPeriod p hu hseed n (by omega) (by omega)
    p ∣ d.1 ∧ 0 < d.1 ∧ η.IsLetterAdmissibleSeq (u 0) d.2 ∧
      (∃ i : Fin d.1, d.1 - p ≤ i.1 ∧ (d.2 i).1 ≠ []) ∧
      List.infPrefix (fun k : ℕ ↦ u k) n.toNat = η.admissibleWord d.2 := by
  have heq := repDecompWithPeriod_eq_pos hu hseed hn (by omega) (by omega)
  have hsp := (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
    (by omega : 1 ≤ n.toNat)).choose_spec.1
  generalize (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
    (by omega : 1 ≤ n.toNat)).choose = x at heq hsp
  subst x
  exact hsp

/-- Specification of `repDecompWithPeriod` for `n ≤ -2`. -/
theorem repDecompWithPeriod_spec_neg {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2) :
    let d := repDecompWithPeriod p hu hseed n (by omega) (by omega)
    p ∣ d.1 ∧ 0 < d.1 ∧ η.IsLetterAdmissibleSeq (u (-1)) d.2 ∧
      (∃ hpk : 0 < p ∧ p ≤ d.1,
        η.admissibleWord (fun j : Fin p ↦ d.2 ⟨d.1 - p + j.1, by omega⟩) ++
          [(d.2 ⟨d.1 - p, by omega⟩).2] ≠ η.iterWord (u (-1)) p) ∧
      (∃ _ : -((η.iterWord (u (-1)) d.1).length : ℤ) ≤ n,
        (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1) (η.iterWord (u (-1)) d.1).length).take
          ((η.iterWord (u (-1)) d.1).length - (-n).toNat) = η.admissibleWord d.2) := by
  have heq := repDecompWithPeriod_eq_neg hu hseed hn (by omega) (by omega)
  have hsp := (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
    (by omega : n ≤ -2)).choose_spec.1
  generalize (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
    (by omega : n ≤ -2)).choose = x at heq hsp
  subst x
  exact hsp

theorem repDecomp_dvd_and_pos {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    p ∣ d.1 ∧ 0 < d.1 := by
  by_cases hn : 1 ≤ n
  · have hsp := repDecompWithPeriod_spec_pos hu hseed hn
    exact ⟨hsp.1, hsp.2.1⟩
  · have hsp := repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)
    exact ⟨hsp.1, hsp.2.1⟩

private lemma repDecomp_spec_pos_with {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn : 1 ≤ n) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    p ∣ d.1 ∧ 0 < d.1 ∧ η.IsLetterAdmissibleSeq (u 0) d.2 ∧
      (∃ i : Fin d.1, d.1 - p ≤ i.1 ∧ (d.2 i).1 ≠ []) ∧
      List.infPrefix (fun k : ℕ ↦ u k) n.toNat = η.admissibleWord d.2 :=
  repDecompWithPeriod_spec_pos hu hseed hn

private lemma repDecomp_spec_neg_with {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn : n ≤ -2) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    p ∣ d.1 ∧ 0 < d.1 ∧ η.IsLetterAdmissibleSeq (u (-1)) d.2 ∧
      (∃ hpk : 0 < p ∧ p ≤ d.1,
        η.admissibleWord (fun j : Fin p ↦ d.2 ⟨d.1 - p + j.1, by omega⟩) ++
          [(d.2 ⟨d.1 - p, by omega⟩).2] ≠ η.iterWord (u (-1)) p) ∧
      (∃ _ : -((η.iterWord (u (-1)) d.1).length : ℤ) ≤ n,
        (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1) (η.iterWord (u (-1)) d.1).length).take
          ((η.iterWord (u (-1)) d.1).length - (-n).toNat) = η.admissibleWord d.2) :=
  repDecompWithPeriod_spec_neg hu hseed hn

private lemma repDecomp_head_eq {η : WordMorphism A} {u : ℤ → A} (p : ℕ)
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    u n = (d.2 ⟨0, (repDecomp_dvd_and_pos hu hseed hn0 hn1).2⟩).2 := by
  let d := repDecompWithPeriod p hu hseed n hn0 hn1
  have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
  by_cases hn : 1 ≤ n
  · have hsp := repDecomp_spec_pos_with hu hseed hn hn0 hn1
    have hpref := η.admissibleWord_prefix_iterWord hd_props.2 hsp.2.2.1
    rw [← hsp.2.2.2.2] at hpref
    obtain ⟨k_mul, hk_mul⟩ := hsp.1
    have hinf := hu.right.infPrefix_iterWord_mul k_mul
    simp only [Nat.cast_zero] at hinf
    rw [← hk_mul] at hinf
    have hpref' : List.infPrefix (fun k : ℕ ↦ u k) n.toNat ++ [(d.2 ⟨0, hd_props.2⟩).2] <+:
        List.infPrefix (fun k : ℕ ↦ u k) (η.iterWord (u 0) d.1).length := by
      simpa [d, hinf] using hpref
    rcases hpref' with ⟨t, ht⟩
    have hlt_n := (rightPeriod_block_bounds hu.right rfl hsp.1 hsp.2.1 hsp.2.2.1
      hsp.2.2.2.1 hsp.2.2.2.2).2
    have hget := congrArg (·[n.toNat]?) ht
    rw [List.getElem?_append_left (by simp),
      List.getElem?_append_right (by simp), List.length_infPrefix,
      Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_getElem (by simpa [List.length_infPrefix] using hlt_n),
      List.getElem_infPrefix, Option.some.injEq] at hget
    have hn_eq : ((n.toNat : ℕ) : ℤ) = n := by omega
    simpa [hn_eq] using hget.symm
  · have hsp := repDecomp_spec_neg_with hu hseed (by omega) hn0 hn1
    rcases hsp.2.2.2.2 with ⟨hle, heq⟩
    have hpref := η.admissibleWord_prefix_iterWord hd_props.2 hsp.2.2.1
    rw [← heq] at hpref
    obtain ⟨k_mul, hk_mul⟩ := hsp.1
    have hslice := hu.left.leftSlice_iterWord_mul k_mul
    change leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
        (η.iterWord (u (-1)) (p * k_mul)).length = η.iterWord (u (-1)) (p * k_mul) at hslice
    rw [← hk_mul] at hslice
    have hpref' : (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
          (η.iterWord (u (-1)) d.1).length).take
          ((η.iterWord (u (-1)) d.1).length - (-n).toNat) ++
        [(d.2 ⟨0, hd_props.2⟩).2] <+:
        leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1) (η.iterWord (u (-1)) d.1).length := by
      simpa [d, hslice] using hpref
    rcases hpref' with ⟨t, ht⟩
    let idx := (η.iterWord (u (-1)) d.1).length - (-n).toNat
    have hlt_idx : idx < (η.iterWord (u (-1)) d.1).length := by
      dsimp only [idx, d]; omega
    have hget := congrArg (·[idx]?) ht
    have htake_len : ((leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
        (η.iterWord (u (-1)) d.1).length).take idx).length = idx := by
      rw [List.length_take, length_leftSlice, Nat.min_eq_left hlt_idx.le]
    rw [List.getElem?_append_left
        (by simp [List.length_take, length_leftSlice]; dsimp only [idx]; omega),
      List.getElem?_append_right
        (by rw [List.length_take, length_leftSlice]; dsimp only [idx]; omega),
      htake_len, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_getElem (by simpa [length_leftSlice] using hlt_idx),
      getElem_leftSlice _ hlt_idx, Option.some.injEq] at hget
    have hidx_z : (-(η.iterWord (u (-1)) d.1).length : ℤ) + (idx : ℤ) = n := by
      dsimp only [idx, d]; omega
    simpa [hidx_z] using hget.symm

end DecompAndHelpers

section ComplementRepresentation

variable {A : Type*} [Fintype A]

/-- The Dumont–Thomas complement representation
`\rep_{u}(n) \in \{\mathtt{0},\mathtt{1}\}\mathcal{D}^*`, generalized to any two-sided period `p`
of `u`. -/
noncomputable def repWithPeriod {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ) :
    List (Fin η.maxImageLen) :=
  if h0 : n = 0 then [digitZero hη]
  else if h1 : n = -1 then [digitOne hη]
  else
    let d := repDecompWithPeriod p hu hseed n h0 h1
    if hn : 1 ≤ n then
      digitZero hη :: admissibleDigits d.2 (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
    else
      digitOne hη :: admissibleDigits d.2
        (repDecompWithPeriod_spec_neg hu hseed (by omega)).2.2.1

/-- Definitional expansion of `repWithPeriod`. -/
theorem repWithPeriod_def {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ) :
    repWithPeriod hη p hu hseed n =
      if h0 : n = 0 then [digitZero hη]
      else if h1 : n = -1 then [digitOne hη]
      else
        let d := repDecompWithPeriod p hu hseed n h0 h1
        if hn : 1 ≤ n then
          digitZero hη :: admissibleDigits d.2 (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
        else
          digitOne hη :: admissibleDigits d.2
            (repDecompWithPeriod_spec_neg hu hseed (by omega)).2.2.1 := by
  rw [repWithPeriod]

/-- Canonical Dumont–Thomas complement numeration system `\rep_u`, using the minimal period
`twoSidedPeriod η hu` of `u`. -/
noncomputable def rep {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) (n : ℤ) :
    List (Fin η.maxImageLen) :=
  repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n

theorem rep_def {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) (n : ℤ) :
    rep hη hu hseed n =
      repWithPeriod hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n := by
  rw [rep]

@[simp, grind =]
theorem repWithPeriod_zero {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) :
    repWithPeriod hη p hu hseed 0 = [digitZero hη] := by
  simp [repWithPeriod_def]

@[simp, grind =]
theorem repWithPeriod_neg_one {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) :
    repWithPeriod hη p hu hseed (-1) = [digitOne hη] := by
  simp [repWithPeriod_def]

@[simp, grind =]
theorem rep_zero {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) :
    rep hη hu hseed 0 = [digitZero hη] :=
  repWithPeriod_zero hη _ _ hseed

@[simp, grind =]
theorem rep_neg_one {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) :
    rep hη hu hseed (-1) = [digitOne hη] :=
  repWithPeriod_neg_one hη _ _ hseed

/-- Every word `repWithPeriod hη p hu hseed n` starts with `0` for `0 ≤ n` and `1` for `n < 0`,
and has length `ℓ * p + 1` for some `ℓ : ℕ`. -/
theorem repWithPeriod_head_and_length {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ) :
    (0 ≤ n → ∃ v : List (Fin η.maxImageLen),
      repWithPeriod hη p hu hseed n = digitZero hη :: v ∧ p ∣ v.length) ∧
    (n < 0 → ∃ v : List (Fin η.maxImageLen),
      repWithPeriod hη p hu hseed n = digitOne hη :: v ∧ p ∣ v.length) := by
  constructor
  · intro hn
    by_cases h0 : n = 0
    · subst h0; exact ⟨[], repWithPeriod_zero hη p hu hseed, ⟨0, by simp⟩⟩
    · have hn1 : 1 ≤ n := by omega
      have hne1 : n ≠ -1 := by omega
      simp only [repWithPeriod_def, h0, hne1, hn1, ↓reduceDIte]
      exact ⟨_, rfl, by simpa using (repDecompWithPeriod_spec_pos hu hseed hn1).1⟩
  · intro hn
    by_cases h1 : n = -1
    · subst h1; exact ⟨[], repWithPeriod_neg_one hη p hu hseed, ⟨0, by simp⟩⟩
    · have h0 : n ≠ 0 := by omega
      have hnot : ¬ (1 : ℤ) ≤ n := by omega
      have hn2 : n ≤ -2 := by omega
      simp only [repWithPeriod_def, h0, h1, hnot, ↓reduceDIte]
      exact ⟨_, rfl, by simpa using (repDecompWithPeriod_spec_neg hu hseed hn2).1⟩

/-- Canonical-period version of `repWithPeriod_head_and_length`. -/
theorem rep_head_and_length {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) (n : ℤ) :
    (0 ≤ n → ∃ v : List (Fin η.maxImageLen),
      rep hη hu hseed n = digitZero hη :: v ∧ twoSidedPeriod η hu ∣ v.length) ∧
    (n < 0 → ∃ v : List (Fin η.maxImageLen),
      rep hη hu hseed n = digitOne hη :: v ∧ twoSidedPeriod η hu ∣ v.length) :=
  repWithPeriod_head_and_length hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
    hseed n

/-- Tail form of `repWithPeriod` for `n ≥ 1`:
`\rep_u(n) = \mathtt{0} \odot \tail_{\eta,k,u_0}(n)`. -/
theorem repWithPeriod_eq_cons_tail_pos {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n) :
    let d := repDecompWithPeriod p hu hseed n (by omega) (by omega)
    ∃ hk : 0 < d.1, ∃ hlt : n.toNat < (η.iterWord (u 0) d.1).length,
      repWithPeriod hη p hu hseed n = digitZero hη :: tail η d.1 hk (u 0) n.toNat hlt := by
  have hspec := repDecompWithPeriod_spec_pos hu hseed hn
  have hsum : η.admissibleLengthSum
      (repDecompWithPeriod p hu hseed n (by omega) (by omega)).2 = n.toNat := by
    have hlen := congrArg List.length hspec.2.2.2.2
    simpa [length_admissibleWord] using hlen.symm
  have hlt : n.toNat < (η.iterWord (u 0)
      (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1).length := by
    rw [← hsum]
    exact η.admissibleLengthSum_lt_iterWord hspec.2.1 hspec.2.2.1
  refine ⟨hspec.2.1, hlt, ?_⟩
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  simp only [repWithPeriod_def, h0, h1, hn, ↓reduceDIte]
  rw [tail_eq_admissibleDigits_of_sum_eq η _ hspec.2.1 (u 0) n.toNat hlt hspec.2.2.1 hsum]

/-- Tail form of `repWithPeriod` for `n ≤ -2`:
`\rep_u(n) = \mathtt{1} \odot \tail_{\eta,k,u_{-1}}(|\eta^k(u_{-1})| + n)`. -/
theorem repWithPeriod_eq_cons_tail_neg {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2) :
    let d := repDecompWithPeriod p hu hseed n (by omega) (by omega)
    ∃ hk : 0 < d.1,
      ∃ hlt : (η.iterWord (u (-1)) d.1).length - (-n).toNat <
        (η.iterWord (u (-1)) d.1).length,
      repWithPeriod hη p hu hseed n =
        digitOne hη :: tail η d.1 hk (u (-1))
          ((η.iterWord (u (-1)) d.1).length - (-n).toNat) hlt := by
  have hspec := repDecompWithPeriod_spec_neg hu hseed hn
  rcases hspec.2.2.2.2 with ⟨hle, heq⟩
  have hsum : η.admissibleLengthSum
      (repDecompWithPeriod p hu hseed n (by omega) (by omega)).2 =
      (η.iterWord (u (-1)) (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1).length -
        (-n).toNat := by
    have hlen := congrArg List.length heq
    rw [List.length_take, length_leftSlice, Nat.min_eq_left (by omega), length_admissibleWord]
      at hlen
    exact hlen.symm
  have hlt : (η.iterWord (u (-1))
      (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1).length - (-n).toNat <
      (η.iterWord (u (-1)) (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1).length := by
    have := η.admissibleLengthSum_lt_iterWord hspec.2.1 hspec.2.2.1
    omega
  refine ⟨hspec.2.1, hlt, ?_⟩
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  simp only [repWithPeriod_def, h0, h1, hnot, ↓reduceDIte]
  rw [tail_eq_admissibleDigits_of_sum_eq η _ hspec.2.1 (u (-1)) _ hlt hspec.2.2.1 hsum]

/-- Canonical-period tail form of `rep` for `n ≥ 1`. -/
theorem rep_eq_cons_tail_pos {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n) :
    let d := repDecompWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
      hseed n (by omega) (by omega)
    ∃ hk : 0 < d.1, ∃ hlt : n.toNat < (η.iterWord (u 0) d.1).length,
      rep hη hu hseed n = digitZero hη :: tail η d.1 hk (u 0) n.toNat hlt :=
  repWithPeriod_eq_cons_tail_pos hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
    hseed hn

/-- Canonical-period tail form of `rep` for `n ≤ -2`. -/
theorem rep_eq_cons_tail_neg {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2) :
    let d := repDecompWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
      hseed n (by omega) (by omega)
    ∃ hk : 0 < d.1,
      ∃ hlt : (η.iterWord (u (-1)) d.1).length - (-n).toNat <
        (η.iterWord (u (-1)) d.1).length,
      rep hη hu hseed n =
        digitOne hη :: tail η d.1 hk (u (-1))
          ((η.iterWord (u (-1)) d.1).length - (-n).toNat) hlt :=
  repWithPeriod_eq_cons_tail_neg hη (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
    hseed hn

end ComplementRepresentation

section QuotientAndRemainder

variable {A : Type*}

/-- The `u`-quotient of `n ∈ ℤ \ {-1, 0}` with respect to period `p`. -/
noncomputable def uQuotientWithPeriod {η : WordMorphism A} {u : ℤ → A} (p : ℕ)
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) : ℤ :=
  let d := repDecompWithPeriod p hu hseed n hn0 hn1
  let hdp := repDecomp_dvd_and_pos hu hseed hn0 hn1
  let qSum : ℕ := η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
    d.2 ⟨p + j.1, by have := Nat.le_of_dvd hdp.2 hdp.1; omega⟩)
  if 1 ≤ n then (qSum : ℤ)
  else (qSum : ℤ) - ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ)

/-- The `u`-remainder of `n ∈ ℤ \ {-1, 0}` with respect to period `p`. -/
noncomputable def uRemainderWithPeriod {η : WordMorphism A} {u : ℤ → A} (p : ℕ)
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) : ℕ :=
  let d := repDecompWithPeriod p hu hseed n hn0 hn1
  let hdp := repDecomp_dvd_and_pos hu hseed hn0 hn1
  η.admissibleLengthSum (fun j : Fin p ↦
    d.2 ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_dvd hdp.2 hdp.1)⟩)

/-- Canonical `u`-quotient at the minimal period of `u`. -/
noncomputable def uQuotient {η : WordMorphism A} {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) : ℤ :=
  uQuotientWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n hn0 hn1

theorem uQuotient_def {η : WordMorphism A} {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    uQuotient hu hseed n hn0 hn1 =
      uQuotientWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n
        hn0 hn1 := by
  rw [uQuotient]

/-- Canonical `u`-remainder at the minimal period of `u`. -/
noncomputable def uRemainder {η : WordMorphism A} {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) : ℕ :=
  uRemainderWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n hn0 hn1

theorem uRemainder_def {η : WordMorphism A} {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    uRemainder hu hseed n hn0 hn1 =
      uRemainderWithPeriod (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu) hseed n
        hn0 hn1 := by
  rw [uRemainder]

private lemma admissibleLengthSum_split_p_exact {η : WordMorphism A} (hη : η.IsNonErasing)
    {k p : ℕ} (hpk : p ≤ k) (seq : Fin k → List A × A) :
    η.admissibleLengthSum seq =
      ((η.pow p).expand (η.admissibleWord
        (fun j : Fin (k - p) ↦ seq ⟨p + j.1, by omega⟩))).length +
        η.admissibleLengthSum (fun j : Fin p ↦ seq ⟨j.1, by omega⟩) ∧
      η.admissibleLengthSum (fun j : Fin (k - p) ↦ seq ⟨p + j.1, by omega⟩) ≤
        ((η.pow p).expand (η.admissibleWord
          (fun j : Fin (k - p) ↦ seq ⟨p + j.1, by omega⟩))).length := by
  refine ⟨?_, ?_⟩
  · have hword := congrArg List.length (admissibleWord_split_add (η := η) hpk seq)
    simpa [length_admissibleWord, List.length_append] using hword
  · rw [← length_admissibleWord]
    exact (hη.pow p).length_le_expand _

private lemma quotient_neg_le_neg_two {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2)
    (hkp_pos : 0 < (repDecompWithPeriod p hu hseed n (by omega) (by omega)).1 - p) :
    uQuotientWithPeriod p hu hseed n (by omega) (by omega) ≤ -2 := by
  obtain ⟨hp, hnoner, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  let d := repDecompWithPeriod p hu hseed n (by omega) (by omega)
  let q := uQuotientWithPeriod p hu hseed n (by omega) (by omega)
  have hsp := repDecompWithPeriod_spec_neg hu hseed hn
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  have hq_eq : q =
      (η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦ d.2 ⟨p + j.1, by omega⟩) : ℤ) -
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := by
    dsimp only [q, uQuotientWithPeriod, d]
    simp only [hnot, ↓reduceIte]
  let seqTop : Fin (d.1 - p) → List A × A := fun j ↦ d.2 ⟨p + j.1, by omega⟩
  have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
    isLetterAdmissibleSeq_slice_top_add hsp.2.2.2.1.1.2 hsp.2.2.1
  have hlt_top := η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
  by_contra! hgt
  have hq_neg1 : q = -1 := by
    have : (η.admissibleLengthSum seqTop : ℤ) <
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := Int.ofNat_lt.2 hlt_top
    change q = (η.admissibleLengthSum seqTop : ℤ) -
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) at hq_eq
    omega
  have hsum_top_eq : η.admissibleLengthSum seqTop =
      (η.iterWord (u (-1)) (d.1 - p)).length - 1 := by
    have : (η.admissibleLengthSum seqTop : ℤ) <
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := Int.ofNat_lt.2 hlt_top
    change q = (η.admissibleLengthSum seqTop : ℤ) -
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) at hq_eq
    omega
  obtain ⟨k_mul, hk_mul⟩ := hsp.1
  have hk_mul_pos : 0 < k_mul := Nat.pos_of_mul_pos_left (hk_mul ▸ hsp.2.1)
  have hkp_mul : p ∣ d.1 - p := ⟨k_mul - 1, by
    change d.1 = p * k_mul at hk_mul
    rw [hk_mul]; conv_lhs => rw [show k_mul = (k_mul - 1) + 1 by omega, Nat.mul_add,
      Nat.mul_one, Nat.add_sub_cancel]⟩
  have hpk2 : p ≤ d.1 - p := Nat.le_of_dvd hkp_pos hkp_mul
  let m₁ := d.1 - p - p
  have hm₁_add : d.1 - p = m₁ + p := by omega
  let seqTopTop : Fin p → List A × A := fun j ↦ d.2 ⟨d.1 - p + j.1, by omega⟩
  have htop_top_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTopTop :=
    isLetterAdmissibleSeq_slice_top hsp.2.2.2.1.1.2 hsp.2.2.1
  have hpref_pp : η.admissibleWord seqTopTop ++ [(d.2 ⟨d.1 - p, by omega⟩).2] <+:
      η.iterWord (u (-1)) p := by
    simpa [seqTopTop] using η.admissibleWord_prefix_iterWord hp htop_top_adm
  rcases hpref_pp with ⟨t_pp, ht_pp⟩
  have ht_ne : t_pp ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at ht_pp
    exact hsp.2.2.2.1.2 ht_pp
  have hexp_t_pos : 0 < ((η.pow m₁).expand t_pp).length :=
    List.length_pos_of_ne_nil ((hnoner.pow m₁).expand_ne_nil_of_ne_nil ht_ne)
  have hiter_len_split : (η.iterWord (u (-1)) (d.1 - p)).length =
      ((η.pow m₁).expand (η.admissibleWord seqTopTop)).length +
        (η.iterWord (d.2 ⟨d.1 - p, by omega⟩).2 m₁).length +
        ((η.pow m₁).expand t_pp).length := by
    conv_lhs => rw [iterWord_def, hm₁_add, WordMorphism.pow_add, expand_comp, ← iterWord_def,
      ← ht_pp, expand_append, expand_append, expand_singleton, List.length_append,
      List.length_append, ← iterWord_eq_mapLetter_pow]
  have hword_top_len : (η.admissibleWord seqTop).length =
      ((η.pow m₁).expand (η.admissibleWord seqTopTop)).length +
        (η.admissibleWord (fun j : Fin m₁ ↦ seqTop ⟨j.1, by omega⟩)).length := by
    have h1 := congrArg List.length (admissibleWord_split_sub (η := η) hpk2 seqTop)
    simp only [List.length_append] at h1
    rw [h1]
    have hfst : (fun j : Fin p ↦ seqTop ⟨d.1 - p - p + j.1, by
        have := j.isLt; omega⟩) = seqTopTop := by
      funext j
      exact congrArg d.2 (Fin.ext (by dsimp only [seqTop, seqTopTop]; omega))
    have hsnd : (fun j : Fin (d.1 - p - p) ↦ seqTop ⟨j.1, by omega⟩) =
        (fun j : Fin m₁ ↦ seqTop ⟨j.1, by omega⟩) := rfl
    rw [hfst, hsnd]
  have hbot_m1_le : (η.admissibleWord (fun j : Fin m₁ ↦ seqTop ⟨j.1, by omega⟩)).length + 1 ≤
      (η.iterWord (d.2 ⟨d.1 - p, by omega⟩).2 m₁).length := by
    by_cases hm₁0 : m₁ = 0
    · have hnil : (η.admissibleWord (fun j : Fin m₁ ↦ seqTop ⟨j.1, by omega⟩)).length = 0 := by
        rw [length_admissibleWord, admissibleLengthSum_def]
        exact Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
      have hlen1 : (η.iterWord (d.2 ⟨d.1 - p, by omega⟩).2 m₁).length = 1 := by
        rw [hm₁0, iterWord_zero, List.length_singleton]
      omega
    · have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero hm₁0
      have hm₁_lt : m₁ < d.1 - p := by omega
      have hsBot_adm : η.IsLetterAdmissibleSeq (d.2 ⟨d.1 - p, by omega⟩).2
          (fun j : Fin m₁ ↦ seqTop ⟨j.1, by omega⟩) := by
        have h1 := isLetterAdmissibleSeq_slice_bot hm₁_lt htop_adm
        have hid : (seqTop ⟨m₁, hm₁_lt⟩).2 = (d.2 ⟨d.1 - p, by omega⟩).2 := by
          simp only [seqTop]
          exact congrArg (fun idx ↦ (d.2 idx).2) (Fin.ext (by dsimp [m₁]; omega))
        rwa [hid] at h1
      have hlt_m1 := η.admissibleLengthSum_lt_iterWord hm₁_pos hsBot_adm
      rw [← length_admissibleWord] at hlt_m1
      omega
  rw [← length_admissibleWord] at hsum_top_eq
  omega

/-- Bounds on `uQuotientWithPeriod` (`0 ≤ q < n` or `n < q ≤ -1`) and strict decrease
`|q| < |n|`, plus state-letter identification `u q` and remainder bound `r < |η^p(u q)|`. -/
theorem uQuotientWithPeriod_props {η : WordMorphism A} {u : ℤ → A} (p : ℕ)
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) (n : ℤ)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let q := uQuotientWithPeriod p hu hseed n hn0 hn1
    let r := uRemainderWithPeriod p hu hseed n hn0 hn1
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    (1 ≤ n → 0 ≤ q ∧ q < n) ∧
    (n ≤ -2 → n < q ∧ q ≤ -1) ∧
    q.natAbs < n.natAbs ∧
    (∃ hpk : p ≤ d.1,
      (∀ _hkp : 0 < d.1 - p, (d.2 ⟨p, by omega⟩).2 = u q) ∧
      (d.1 = p → u q = if 1 ≤ n then u 0 else u (-1))) ∧
    r < (η.iterWord (u q) p).length := by
  obtain ⟨hp, hη, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  let d := repDecompWithPeriod p hu hseed n hn0 hn1
  let q := uQuotientWithPeriod p hu hseed n hn0 hn1
  let r := uRemainderWithPeriod p hu hseed n hn0 hn1
  have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
  have hpk : p ≤ d.1 := Nat.le_of_dvd hd_props.2 hd_props.1
  have hq_nonneg_lt : 1 ≤ n → 0 ≤ q ∧ q < n := by
    intro hn
    have hsp := repDecompWithPeriod_spec_pos hu hseed hn
    have hq_eq : q = (η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
        d.2 ⟨p + j.1, by omega⟩) : ℤ) := by
      dsimp only [q, uQuotientWithPeriod, d]
      simp only [hn, ↓reduceIte]
    by_cases hk0 : d.1 = p
    · have hq0 : q = 0 := by
        rw [hq_eq, admissibleLengthSum_eq_zero_of_eq hk0]
        rfl
      omega
    · have hkp_pos : 0 < d.1 - p := by omega
      have htop_adm : η.IsLetterAdmissibleSeq (u 0)
          (fun j : Fin (d.1 - p) ↦ d.2 ⟨p + j.1, by omega⟩) :=
        isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
      have hlt_top := η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
      have hlt_n := rightPeriod_block_bounds hu.right rfl hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1
        hsp.2.2.2.2
      simp only [Nat.cast_zero] at hlt_n
      have hlo : (η.iterWord (u 0) (d.1 - p)).length ≤ n.toNat := hlt_n.1
      have hlt_top' : η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
          d.2 ⟨p + j.1, by omega⟩) < (η.iterWord (u 0) (d.1 - p)).length := hlt_top
      omega
  have hq_neg_lt : n ≤ -2 → n < q ∧ q ≤ -1 := by
    intro hn
    have hsp := repDecompWithPeriod_spec_neg hu hseed hn
    rcases hsp.2.2.2.2 with ⟨hle_n, heq_n⟩
    have hnot : ¬ (1 : ℤ) ≤ n := by omega
    have hq_eq : q =
        (η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦ d.2 ⟨p + j.1, by omega⟩) : ℤ) -
          ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := by
      dsimp only [q, uQuotientWithPeriod, d]
      simp only [hnot, ↓reduceIte]
    have hbounds := leftPeriod_block_bounds hu.left rfl hsp.2.2.1 hsp.2.2.2.1.1
      hsp.2.2.2.1.2 hle_n hn heq_n
    have hhi : n < -((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := hbounds.2
    by_cases hk0 : d.1 = p
    · have hq_neg1 : q = -1 := by
        rw [hq_eq, admissibleLengthSum_eq_zero_of_eq hk0,
          show d.1 - p = 0 by omega, iterWord_zero, List.length_singleton]
        norm_num
      omega
    · have hkp_pos : 0 < d.1 - p := by omega
      have htop_adm : η.IsLetterAdmissibleSeq (u (-1))
          (fun j : Fin (d.1 - p) ↦ d.2 ⟨p + j.1, by omega⟩) :=
        isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
      have hlt_top : η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
          d.2 ⟨p + j.1, by omega⟩) < (η.iterWord (u (-1)) (d.1 - p)).length :=
        η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
      omega
  have hnatAbs : q.natAbs < n.natAbs := by
    by_cases hn : 1 ≤ n
    · obtain ⟨h1, h2⟩ := hq_nonneg_lt hn; omega
    · obtain ⟨h1, h2⟩ := hq_neg_lt (by omega); omega
  have hletter : ∃ hpk' : p ≤ d.1,
      (∀ _hkp : 0 < d.1 - p, (d.2 ⟨p, by omega⟩).2 = u q) ∧
      (d.1 = p → u q = if 1 ≤ n then u 0 else u (-1)) := by
    refine ⟨hpk, ?_, ?_⟩
    · intro hkp_pos
      let seqTop : Fin (d.1 - p) → List A × A := fun j ↦ d.2 ⟨p + j.1, by omega⟩
      by_cases hn : 1 ≤ n
      · have hsp := repDecompWithPeriod_spec_pos hu hseed hn
        have hq_eq : q = (η.admissibleLengthSum seqTop : ℤ) := by
          dsimp only [q, uQuotientWithPeriod, d, seqTop]
          simp only [hn, ↓reduceIte]
        have htop_adm : η.IsLetterAdmissibleSeq (u 0) seqTop :=
          isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
        have hpref := η.admissibleWord_prefix_iterWord hkp_pos htop_adm
        obtain ⟨k_mul, hk_mul⟩ := hsp.1
        have hk_mul_pos : 0 < k_mul := Nat.pos_of_mul_pos_left (hk_mul ▸ hsp.2.1)
        have hkp_mul : p ∣ d.1 - p := ⟨k_mul - 1, by
          change d.1 = p * k_mul at hk_mul
          rw [hk_mul]; conv_lhs => rw [show k_mul = (k_mul - 1) + 1 by omega, Nat.mul_add,
            Nat.mul_one, Nat.add_sub_cancel]⟩
        rcases hkp_mul with ⟨ℓ', hℓ'⟩
        have hinf := hu.right.infPrefix_iterWord_mul ℓ'
        simp only [Nat.cast_zero] at hinf
        rw [← hℓ'] at hinf
        have hpref_u : η.admissibleWord seqTop ++ [(d.2 ⟨p, by omega⟩).2] <+:
            List.infPrefix (fun k : ℕ ↦ u k) (η.iterWord (u 0) (d.1 - p)).length := by
          rw [hinf]
          simpa [seqTop] using hpref
        rcases hpref_u with ⟨t, ht⟩
        have hget := congrArg (·[η.admissibleLengthSum seqTop]?) ht
        have hlen_w : (η.admissibleWord seqTop).length = η.admissibleLengthSum seqTop :=
          length_admissibleWord _ _
        have hlt_w := η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
        rw [List.getElem?_append_left (by simp [hlen_w]),
          List.getElem?_append_right (by simp [hlen_w]), hlen_w, Nat.sub_self,
          List.getElem?_cons_zero,
          List.getElem?_eq_getElem (by simpa [List.length_infPrefix] using hlt_w),
          List.getElem_infPrefix, Option.some.injEq] at hget
        rw [hq_eq]
        exact hget
      · have hsp := repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)
        have hnot : ¬ (1 : ℤ) ≤ n := by omega
        have hq_eq : q = (η.admissibleLengthSum seqTop : ℤ) -
            ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := by
          dsimp only [q, uQuotientWithPeriod, d, seqTop]
          simp only [hnot, ↓reduceIte]
        have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
          isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
        have hpref := η.admissibleWord_prefix_iterWord hkp_pos htop_adm
        obtain ⟨k_mul, hk_mul⟩ := hsp.1
        have hk_mul_pos : 0 < k_mul := Nat.pos_of_mul_pos_left (hk_mul ▸ hsp.2.1)
        have hkp_mul : p ∣ d.1 - p := ⟨k_mul - 1, by
          change d.1 = p * k_mul at hk_mul
          rw [hk_mul]; conv_lhs => rw [show k_mul = (k_mul - 1) + 1 by omega, Nat.mul_add,
            Nat.mul_one, Nat.add_sub_cancel]⟩
        rcases hkp_mul with ⟨ℓ', hℓ'⟩
        have hslice := hu.left.leftSlice_iterWord_mul ℓ'
        change leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
            (η.iterWord (u (-1)) (p * ℓ')).length = η.iterWord (u (-1)) (p * ℓ') at hslice
        rw [← hℓ'] at hslice
        have hpref_u : η.admissibleWord seqTop ++ [(d.2 ⟨p, by omega⟩).2] <+:
            leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
              (η.iterWord (u (-1)) (d.1 - p)).length := by
          rw [hslice]
          simpa [seqTop] using hpref
        rcases hpref_u with ⟨t, ht⟩
        have hget := congrArg (·[η.admissibleLengthSum seqTop]?) ht
        have hlen_w : (η.admissibleWord seqTop).length = η.admissibleLengthSum seqTop :=
          length_admissibleWord _ _
        have hlt_w := η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
        rw [List.getElem?_append_left (by simp [hlen_w]),
          List.getElem?_append_right (by simp [hlen_w]), hlen_w, Nat.sub_self,
          List.getElem?_cons_zero,
          List.getElem?_eq_getElem (by simpa [length_leftSlice] using hlt_w),
          getElem_leftSlice _ hlt_w, Option.some.injEq] at hget
        rw [hq_eq]
        have hidx : (-(η.iterWord (u (-1)) (d.1 - p)).length : ℤ) +
            (η.admissibleLengthSum seqTop : ℤ) =
            (η.admissibleLengthSum seqTop : ℤ) - ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := by
          omega
        simpa [hidx] using hget
    · intro hd_eq
      by_cases hn : 1 ≤ n
      · have hq0 : q = 0 := by
          dsimp only [q, uQuotientWithPeriod, d]
          simp only [hn, ↓reduceIte]
          rw [admissibleLengthSum_eq_zero_of_eq hd_eq]
          rfl
        simp [hn, hq0]
      · have hnot : ¬ (1 : ℤ) ≤ n := by omega
        have hq1 : q = -1 := by
          dsimp only [q, uQuotientWithPeriod, d]
          simp only [hnot, ↓reduceIte]
          rw [admissibleLengthSum_eq_zero_of_eq hd_eq,
            show d.1 - p = 0 by omega, iterWord_zero, List.length_singleton]
          norm_num
        simp [hnot, hq1]
  have hr_lt : r < (η.iterWord (u q) p).length := by
    let seqBot : Fin p → List A × A := fun j ↦ d.2 ⟨j.1, by omega⟩
    have hbot_adm : η.IsLetterAdmissibleSeq (u q) seqBot := by
      by_cases hkp_pos : 0 < d.1 - p
      · rw [← hletter.2.1 hkp_pos]
        by_cases hn : 1 ≤ n
        · exact isLetterAdmissibleSeq_slice_bot (by omega : p < d.1)
            (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
        · exact isLetterAdmissibleSeq_slice_bot (by omega : p < d.1)
            (repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)).2.2.1
      · have hd_eq : d.1 = p := by omega
        rw [hletter.2.2 hd_eq]
        by_cases hn : 1 ≤ n
        · simp only [hn, ↓reduceIte]
          exact isLetterAdmissibleSeq_cast hd_eq (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
        · have hnot : ¬ (1 : ℤ) ≤ n := by omega
          simp only [hnot, ↓reduceIte]
          exact isLetterAdmissibleSeq_cast hd_eq
            (repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)).2.2.1
    exact η.admissibleLengthSum_lt_iterWord hp hbot_adm
  exact ⟨hq_nonneg_lt, hq_neg_lt, hnatAbs, hletter, hr_lt⟩

/-- Canonical-period version of `uQuotientWithPeriod_props`. -/
theorem uQuotient_props {η : WordMorphism A} {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let q := uQuotient hu hseed n hn0 hn1
    let r := uRemainder hu hseed n hn0 hn1
    let p := twoSidedPeriod η hu
    (1 ≤ n → 0 ≤ q ∧ q < n) ∧ (n ≤ -2 → n < q ∧ q ≤ -1) ∧ q.natAbs < n.natAbs ∧
      r < (η.iterWord (u q) p).length := by
  have h := uQuotientWithPeriod_props (twoSidedPeriod η hu) (isTwoSidedPeriod_twoSidedPeriod η hu)
    hseed n hn0 hn1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- For a `b`-uniform morphism `η` on a periodic point `u` of period `p`, the `u`-quotient `q`
and `u`-remainder `r` of `n ∈ ℤ \ {0, -1}` satisfy `n = b^p * q + r` with `r < b^p`. -/
theorem uQuotientWithPeriod_of_isUniform {η : WordMorphism A} {b : ℕ} (hb : η.IsUniform b)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let q := uQuotientWithPeriod p hu hseed n hn0 hn1
    let r := uRemainderWithPeriod p hu hseed n hn0 hn1
    n = (b ^ p : ℤ) * q + r ∧ r < b ^ p := by
  obtain ⟨hp, hnoner, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  have hpow_unif : (η.pow p).IsUniform (b ^ p) := isUniform_iff.mpr fun c ↦ by
    rw [← iterWord_eq_mapLetter_pow, hb.length_iterWord]
  have hprops := uQuotientWithPeriod_props p hu hseed n hn0 hn1
  refine ⟨?_, ?_⟩
  · let d := repDecompWithPeriod p hu hseed n hn0 hn1
    have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
    have hpk : p ≤ d.1 := Nat.le_of_dvd hd_props.2 hd_props.1
    obtain ⟨hsplit, _⟩ := admissibleLengthSum_split_p_exact hnoner hpk d.2
    let seqTop : Fin (d.1 - p) → List A × A := fun j ↦ d.2 ⟨p + j.1, by omega⟩
    have hexp : ((η.pow p).expand (η.admissibleWord seqTop)).length =
        b ^ p * η.admissibleLengthSum seqTop := by
      rw [hpow_unif.length_expand, length_admissibleWord]
    have hexp_z : (((η.pow p).expand (η.admissibleWord seqTop)).length : ℤ) =
        (b ^ p : ℤ) * (η.admissibleLengthSum seqTop : ℤ) := by exact_mod_cast hexp
    by_cases hn : 1 ≤ n
    · have hsp := repDecomp_spec_pos_with hu hseed hn hn0 hn1
      have hn_sum : η.admissibleLengthSum d.2 = n.toNat := by
        have := congrArg List.length hsp.2.2.2.2
        simpa [length_admissibleWord] using this.symm
      have hq_eq : uQuotientWithPeriod p hu hseed n hn0 hn1 =
          (η.admissibleLengthSum seqTop : ℤ) := by
        dsimp only [uQuotientWithPeriod, seqTop, d]; simp only [hn, ↓reduceIte]
      rw [hq_eq]
      change n = (b ^ p : ℤ) * (η.admissibleLengthSum seqTop : ℤ) +
        (uRemainderWithPeriod p hu hseed n hn0 hn1 : ℤ)
      have hr_def : uRemainderWithPeriod p hu hseed n hn0 hn1 =
          η.admissibleLengthSum (fun j : Fin p ↦ d.2 ⟨j.1, by omega⟩) := rfl
      have hsplit_n : n.toNat =
          ((η.pow p).expand (η.admissibleWord seqTop)).length +
            uRemainderWithPeriod p hu hseed n hn0 hn1 := by
        rw [← hn_sum, hr_def]; exact hsplit
      have hsplit_z : (n.toNat : ℤ) =
          (((η.pow p).expand (η.admissibleWord seqTop)).length : ℤ) +
            (uRemainderWithPeriod p hu hseed n hn0 hn1 : ℤ) := by exact_mod_cast hsplit_n
      have hn_nat : (n.toNat : ℤ) = n := by omega
      linarith
    · have hsp := repDecomp_spec_neg_with hu hseed (by omega) hn0 hn1
      have hnot : ¬ (1 : ℤ) ≤ n := by omega
      rcases hsp.2.2.2.2 with ⟨hle, heq⟩
      have hn_sum : η.admissibleLengthSum d.2 = (η.iterWord (u (-1)) d.1).length -
          (-n).toNat := by
        have h1 := congrArg List.length heq
        rw [List.length_take, length_leftSlice, Nat.min_eq_left (by omega),
          length_admissibleWord] at h1
        exact h1.symm
      have hlen_d : (η.iterWord (u (-1)) d.1).length = b ^ d.1 := hb.length_iterWord _ _
      have hlen_dp : (η.iterWord (u (-1)) (d.1 - p)).length = b ^ (d.1 - p) :=
        hb.length_iterWord _ _
      have hpow_mul : b ^ p * b ^ (d.1 - p) = b ^ d.1 := by
        rw [← _root_.pow_add, Nat.add_sub_of_le hpk]
      have hmul_z : (b ^ p : ℤ) * ((b ^ (d.1 - p) : ℕ) : ℤ) = ((b ^ d.1 : ℕ) : ℤ) := by
        exact_mod_cast hpow_mul
      have hq_eq : uQuotientWithPeriod p hu hseed n hn0 hn1 =
          (η.admissibleLengthSum seqTop : ℤ) - ((b ^ (d.1 - p) : ℕ) : ℤ) := by
        dsimp only [uQuotientWithPeriod, seqTop, d]
        simp only [hnot, ↓reduceIte]
        rw [hlen_dp]
      have hr_def : uRemainderWithPeriod p hu hseed n hn0 hn1 =
          η.admissibleLengthSum (fun j : Fin p ↦ d.2 ⟨j.1, by omega⟩) := rfl
      have hsplit_n : b ^ d.1 - (-n).toNat =
          ((η.pow p).expand (η.admissibleWord seqTop)).length +
            uRemainderWithPeriod p hu hseed n hn0 hn1 := by
        rw [← hlen_d, ← hn_sum, hr_def]; exact hsplit
      have hle' : (-n).toNat ≤ b ^ d.1 := by
        rw [← hlen_d]
        change -((η.iterWord (u (-1)) d.1).length : ℤ) ≤ n at hle
        omega
      have hsplit_z : ((b ^ d.1 : ℕ) : ℤ) - ((-n).toNat : ℤ) =
          (((η.pow p).expand (η.admissibleWord seqTop)).length : ℤ) +
            (uRemainderWithPeriod p hu hseed n hn0 hn1 : ℤ) := by
        have h1 : ((b ^ d.1 - (-n).toNat : ℕ) : ℤ) =
            (((η.pow p).expand (η.admissibleWord seqTop)).length +
              uRemainderWithPeriod p hu hseed n hn0 hn1 : ℕ) :=
          congrArg Nat.cast hsplit_n
        rw [Nat.cast_sub hle', Nat.cast_add] at h1
        exact h1
      have hn_neg : ((-n).toNat : ℤ) = -n := by omega
      rw [hq_eq, Int.mul_sub, hmul_z]
      linarith
  · simpa [hb.length_iterWord] using hprops.2.2.2.2

private lemma uQuotientWithPeriod_eq_pos {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    let hdp := repDecomp_dvd_and_pos hu hseed hn0 hn1
    uQuotientWithPeriod p hu hseed n hn0 hn1 =
      (η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
        d.2 ⟨p + j.1, by have := Nat.le_of_dvd hdp.2 hdp.1; omega⟩) : ℤ) := by
  dsimp only [uQuotientWithPeriod]
  simp only [hn, ↓reduceIte]

private lemma uQuotientWithPeriod_eq_neg {η : WordMorphism A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2)
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    let hdp := repDecomp_dvd_and_pos hu hseed hn0 hn1
    uQuotientWithPeriod p hu hseed n hn0 hn1 =
      (η.admissibleLengthSum (fun j : Fin (d.1 - p) ↦
        d.2 ⟨p + j.1, by have := Nat.le_of_dvd hdp.2 hdp.1; omega⟩) : ℤ) -
        ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) := by
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  dsimp only [uQuotientWithPeriod]
  simp only [hnot, ↓reduceIte]

end QuotientAndRemainder

section RecurrenceLemma

variable {A : Type*} [Fintype A]

private lemma admissibleDigits_eq_of_heq {η : WordMorphism A} {a₁ a₂ : A} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {seq₁ : Fin k₁ → List A × A} {seq₂ : Fin k₂ → List A × A}
    (h₁ : η.IsLetterAdmissibleSeq a₁ seq₁) (h₂ : η.IsLetterAdmissibleSeq a₂ seq₂)
    (hseq : ∀ j : Fin k₁, seq₁ j = seq₂ (Fin.cast hk j)) :
    admissibleDigits seq₁ h₁ = admissibleDigits seq₂ h₂ := by
  subst hk
  have heq : seq₁ = seq₂ := funext hseq
  subst heq
  refine List.ext_getElem (by simp) fun j hj _ ↦ Fin.ext ?_
  simp [getElem_admissibleDigits]

private lemma repWithPeriod_recurrence_pos {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n : ℤ} (hn : 1 ≤ n) (hn0 : n ≠ 0) (hn1 : n ≠ -1)
    (hkp_pos : 0 < (repDecompWithPeriod p hu hseed n hn0 hn1).1 - p) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    let q := uQuotientWithPeriod p hu hseed n hn0 hn1
    let seqBot : Fin p → List A × A := fun j ↦
      d.2 ⟨j.1, lt_of_lt_of_le j.isLt
        (Nat.le_of_dvd (repDecomp_dvd_and_pos hu hseed hn0 hn1).2
          (repDecomp_dvd_and_pos hu hseed hn0 hn1).1)⟩
    ∀ hbot_adm : η.IsLetterAdmissibleSeq (u q) seqBot,
      repWithPeriod hη p hu hseed n =
        repWithPeriod hη p hu hseed q ++ admissibleDigits seqBot hbot_adm := by
  intro d q seqBot hbot_adm
  obtain ⟨hp, hnoner, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
  have hpk : p ≤ d.1 := Nat.le_of_dvd hd_props.2 hd_props.1
  have hprops := uQuotientWithPeriod_props p hu hseed n hn0 hn1
  have hsp : p ∣ d.1 ∧ 0 < d.1 ∧ η.IsLetterAdmissibleSeq (u 0) d.2 ∧
      (∃ i : Fin d.1, d.1 - p ≤ i.1 ∧ (d.2 i).1 ≠ []) ∧
      List.infPrefix (fun k : ℕ ↦ u k) n.toNat = η.admissibleWord d.2 :=
    repDecompWithPeriod_spec_pos hu hseed hn
  have hq_eq := uQuotientWithPeriod_eq_pos hu hseed hn hn0 hn1
  let seqTop : Fin (d.1 - p) → List A × A := fun j ↦ d.2 ⟨p + j.1, by omega⟩
  have hq_eq' : q = (η.admissibleLengthSum seqTop : ℤ) := hq_eq
  have hkp_pos' : 0 < d.1 - p := hkp_pos
  obtain ⟨m, hm⟩ := hsp.1
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hsp.2.1)
  have hkp_dvd : p ∣ d.1 - p := ⟨m - 1, by
    change d.1 = p * m at hm
    rw [hm]; conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add,
      Nat.mul_one, Nat.add_sub_cancel]⟩
  have hpk2 : p ≤ d.1 - p := Nat.le_of_dvd hkp_pos' hkp_dvd
  have hq_ge1 : 1 ≤ q := by
    by_contra! hlt
    have hq_nonneg := (hprops.1 hn).1
    have hq0 : q = 0 := by omega
    have htop_nil : ∀ i : Fin (d.1 - p), (seqTop i).1 = [] := by
      intro i
      have hq_sum : η.admissibleLengthSum seqTop = 0 := by omega
      rw [admissibleLengthSum_def, Finset.sum_eq_zero_iff] at hq_sum
      have hz := hq_sum i (Finset.mem_univ i)
      by_contra hne_nil
      have hpos := List.length_pos_of_ne_nil
        ((hnoner.pow i.1).expand_ne_nil_of_ne_nil hne_nil)
      omega
    obtain ⟨i, hi_ge, hi_ne⟩ := hsp.2.2.2.1
    have hi_lt : i.1 < d.1 := i.isLt
    have hidx_lt : i.1 - p < d.1 - p := by omega
    have h1 := htop_nil ⟨i.1 - p, hidx_lt⟩
    have hid : (⟨p + (i.1 - p), by omega⟩ : Fin d.1) = i :=
      Fin.ext (by dsimp only; omega)
    have h2 : (seqTop ⟨i.1 - p, hidx_lt⟩).1 = (d.2 i).1 := by
      dsimp only [seqTop]; rw [hid]
    rw [h2] at h1
    exact hi_ne h1
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ -1 := by omega
  have hdq := repDecompWithPeriod_spec_pos hu hseed hq_ge1
  have htop_adm : η.IsLetterAdmissibleSeq (u 0) seqTop :=
    isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
  have htop_ne : ∃ i : Fin (d.1 - p), (d.1 - p) - p ≤ i.1 ∧ (seqTop i).1 ≠ [] := by
    obtain ⟨i, hi_ge, hi_ne⟩ := hsp.2.2.2.1
    have hi_lt : i.1 < d.1 := i.isLt
    refine ⟨⟨i.1 - p, by omega⟩, by dsimp only; omega, ?_⟩
    have hid : (⟨p + (i.1 - p), by omega⟩ : Fin d.1) = i := Fin.ext (by dsimp only; omega)
    dsimp only [seqTop]
    rw [hid]
    exact hi_ne
  have htop_inf : List.infPrefix (fun k : ℕ ↦ u k) q.toNat = η.admissibleWord seqTop := by
    have hq_nat : q.toNat = (η.admissibleWord seqTop).length := by
      rw [length_admissibleWord, hq_eq']
      exact Int.toNat_natCast _
    rcases hkp_dvd with ⟨m', hm'⟩
    have hinf := hu.right.infPrefix_iterWord_mul m'
    simp only [Nat.cast_zero] at hinf
    rw [← hm'] at hinf
    have hpref := η.admissibleWord_prefix_iterWord hkp_pos htop_adm
    rw [← hinf] at hpref
    have hlen_le : q.toNat ≤ (η.iterWord (u 0) (d.1 - p)).length := by
      rw [hq_nat, length_admissibleWord]
      exact (η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm).le
    rcases (List.prefix_append _ _).trans hpref with ⟨t, ht⟩
    have htake := congrArg (List.take q.toNat) ht
    rw [List.take_left' hq_nat.symm, List.infPrefix_take, Nat.min_eq_left hlen_le] at htake
    exact htake.symm
  have huniq : repDecompWithPeriod p hu hseed q hq0 hq1 = ⟨d.1 - p, seqTop⟩ :=
    (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
      (by omega : 1 ≤ q.toNat)).unique
      ⟨hdq.1, hdq.2.1, hdq.2.2.1, hdq.2.2.2.1, hdq.2.2.2.2⟩
      ⟨hkp_dvd, hkp_pos, htop_adm, htop_ne, htop_inf⟩
  simp only [repWithPeriod_def, hn0, hn1, hn, hq0, hq1, hq_ge1, ↓reduceDIte]
  congr 1
  have hk_split : d.1 = p + (d.1 - p) := by omega
  let seq' : Fin (p + (d.1 - p)) → List A × A := fun j ↦ d.2 (Fin.cast hk_split.symm j)
  have hseq' : η.IsLetterAdmissibleSeq (u 0) seq' :=
    isLetterAdmissibleSeq_cast hk_split hsp.2.2.1
  rw [admissibleDigits_cast hk_split d.2 hsp.2.2.1 hseq', admissibleDigits_add hkp_pos hseq']
  change admissibleDigits _ _ ++ admissibleDigits _ _ = admissibleDigits _ _ ++ admissibleDigits _ _
  congr 1
  · have hlen_q : (repDecompWithPeriod p hu hseed q hq0 hq1).1 = d.1 - p :=
      congrArg Sigma.fst huniq
    refine admissibleDigits_eq_of_heq hlen_q.symm _ _ fun j ↦ ?_
    change seq' ⟨p + j.1, by omega⟩ =
      (repDecompWithPeriod p hu hseed q hq0 hq1).2 (Fin.cast hlen_q.symm j)
    have hfun : ∀ dq : Σ k : ℕ, Fin k → List A × A, ∀ heq : dq = ⟨d.1 - p, seqTop⟩,
        ∀ j : Fin (d.1 - p),
          seqTop j = dq.2 (Fin.cast (congrArg Sigma.fst heq).symm j) := by
      intro dq heq j; cases heq; rfl
    exact hfun (repDecompWithPeriod p hu hseed q hq0 hq1) huniq j
  · exact admissibleDigits_eq_of_heq rfl _ _ fun _ ↦ rfl

private lemma repWithPeriod_recurrence_neg {η : WordMorphism A} (hη : η.IsSubstitution)
    {u : ℤ → A} (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n : ℤ} (hn : n ≤ -2) (hn0 : n ≠ 0) (hn1 : n ≠ -1)
    (hkp_pos : 0 < (repDecompWithPeriod p hu hseed n hn0 hn1).1 - p) :
    let d := repDecompWithPeriod p hu hseed n hn0 hn1
    let q := uQuotientWithPeriod p hu hseed n hn0 hn1
    let seqBot : Fin p → List A × A := fun j ↦
      d.2 ⟨j.1, lt_of_lt_of_le j.isLt
        (Nat.le_of_dvd (repDecomp_dvd_and_pos hu hseed hn0 hn1).2
          (repDecomp_dvd_and_pos hu hseed hn0 hn1).1)⟩
    ∀ hbot_adm : η.IsLetterAdmissibleSeq (u q) seqBot,
      repWithPeriod hη p hu hseed n =
        repWithPeriod hη p hu hseed q ++ admissibleDigits seqBot hbot_adm := by
  intro d q seqBot hbot_adm
  obtain ⟨hp, hnoner, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
  have hpk : p ≤ d.1 := Nat.le_of_dvd hd_props.2 hd_props.1
  have hsp := repDecomp_spec_neg_with hu hseed hn hn0 hn1
  have hq_le2 : q ≤ -2 := quotient_neg_le_neg_two hu hseed hn hkp_pos
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ -1 := by omega
  have hdq := repDecompWithPeriod_spec_neg hu hseed hq_le2
  obtain ⟨m, hm⟩ := hsp.1
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hsp.2.1)
  have hkp_dvd : p ∣ d.1 - p := ⟨m - 1, by
    change d.1 = p * m at hm
    rw [hm]; conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add,
      Nat.mul_one, Nat.add_sub_cancel]⟩
  let seqTop : Fin (d.1 - p) → List A × A := fun j ↦ d.2 ⟨p + j.1, by omega⟩
  have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
    isLetterAdmissibleSeq_slice_top_add hpk hsp.2.2.1
  have hpk_top : 0 < p ∧ p ≤ d.1 - p := ⟨hp, Nat.le_of_dvd hkp_pos hkp_dvd⟩
  have htop_cond : η.admissibleWord
      (fun j : Fin p ↦ seqTop ⟨(d.1 - p) - p + j.1, by omega⟩) ++
      [(seqTop ⟨(d.1 - p) - p, by omega⟩).2] ≠ η.iterWord (u (-1)) p := by
    have heq1 : (fun j : Fin p ↦ seqTop ⟨(d.1 - p) - p + j.1, by omega⟩) =
        (fun j : Fin p ↦ d.2 ⟨d.1 - p + j.1, by omega⟩) := by
      funext j
      exact congrArg d.2 (Fin.ext (by dsimp only [seqTop]; omega))
    have heq2 : seqTop ⟨(d.1 - p) - p, by omega⟩ = d.2 ⟨d.1 - p, by omega⟩ :=
      congrArg d.2 (Fin.ext (by dsimp only [seqTop]; omega))
    rw [heq1, heq2]
    exact hsp.2.2.2.1.2
  have hq_eq : q = (η.admissibleLengthSum seqTop : ℤ) -
      ((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) :=
    uQuotientWithPeriod_eq_neg hu hseed hn hn0 hn1
  have hlt_top := η.admissibleLengthSum_lt_iterWord hkp_pos htop_adm
  have hq_nat : (-q).toNat = (η.iterWord (u (-1)) (d.1 - p)).length -
      η.admissibleLengthSum seqTop := by
    rw [hq_eq]
    omega
  have hle_q : -((η.iterWord (u (-1)) (d.1 - p)).length : ℤ) ≤ q := by
    rw [hq_eq]
    omega
  have htop_slice : (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
      (η.iterWord (u (-1)) (d.1 - p)).length).take
      ((η.iterWord (u (-1)) (d.1 - p)).length - (-q).toNat) = η.admissibleWord seqTop := by
    rcases hkp_dvd with ⟨m', hm'⟩
    have hslice := hu.left.leftSlice_iterWord_mul m'
    change leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
      (η.iterWord (u (-1)) (p * m')).length = η.iterWord (u (-1)) (p * m') at hslice
    rw [← hm'] at hslice
    have hpref := η.admissibleWord_prefix_iterWord hkp_pos htop_adm
    rcases (List.prefix_append _ _).trans hpref with ⟨t, ht⟩
    have htake := congrArg (List.take (η.admissibleWord seqTop).length) ht
    rw [List.take_left' rfl] at htake
    have hlen_sub : (η.iterWord (u (-1)) (d.1 - p)).length - (-q).toNat =
        (η.admissibleWord seqTop).length := by
      rw [length_admissibleWord, hq_nat]
      omega
    rw [hslice, hlen_sub]
    exact htake.symm
  have huniq : repDecompWithPeriod p hu hseed q hq0 hq1 = ⟨d.1 - p, seqTop⟩ :=
    (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
      hq_le2).unique
      (y₁ := repDecompWithPeriod p hu hseed q hq0 hq1)
      (y₂ := ⟨d.1 - p, seqTop⟩)
      ⟨hdq.1, hdq.2.1, hdq.2.2.1, hdq.2.2.2.1, hdq.2.2.2.2⟩
      ⟨hkp_dvd, hkp_pos, htop_adm, ⟨hpk_top, htop_cond⟩, ⟨hle_q, htop_slice⟩⟩
  have hnot_n : ¬ (1 : ℤ) ≤ n := by omega
  have hnot_q : ¬ (1 : ℤ) ≤ q := by omega
  simp only [repWithPeriod_def, hn0, hn1, hnot_n, hq0, hq1, hnot_q, ↓reduceDIte]
  congr 1
  have hk_split : d.1 = p + (d.1 - p) := by omega
  let seq' : Fin (p + (d.1 - p)) → List A × A := fun j ↦ d.2 (Fin.cast hk_split.symm j)
  have hseq' : η.IsLetterAdmissibleSeq (u (-1)) seq' :=
    isLetterAdmissibleSeq_cast hk_split hsp.2.2.1
  rw [admissibleDigits_cast hk_split d.2 hsp.2.2.1 hseq', admissibleDigits_add hkp_pos hseq']
  change admissibleDigits _ _ ++ admissibleDigits _ _ = admissibleDigits _ _ ++ admissibleDigits _ _
  congr 1
  · have hlen_q : (repDecompWithPeriod p hu hseed q hq0 hq1).1 = d.1 - p :=
      congrArg Sigma.fst huniq
    refine admissibleDigits_eq_of_heq hlen_q.symm _ _ fun j ↦ ?_
    change seq' ⟨p + j.1, by omega⟩ =
      (repDecompWithPeriod p hu hseed q hq0 hq1).2 (Fin.cast hlen_q.symm j)
    have hfun : ∀ dq : Σ k : ℕ, Fin k → List A × A, ∀ heq : dq = ⟨d.1 - p, seqTop⟩,
        ∀ j : Fin (d.1 - p),
          seqTop j = dq.2 (Fin.cast (congrArg Sigma.fst heq).symm j) := by
      intro dq heq j; cases heq; rfl
    exact hfun (repDecompWithPeriod p hu hseed q hq0 hq1) huniq j
  · exact admissibleDigits_eq_of_heq rfl _ _ fun _ ↦ rfl

/-- Recurrence relations `u n = η^p(u q)[r]` and
`\rep_u(n) = \rep_u(q) \odot \tail_{\eta, p, u_q}(r)` for `n ∈ ℤ \ {0, -1}` at period `p`. -/
theorem repWithPeriod_recurrence {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (p : ℕ) (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let q := uQuotientWithPeriod p hu hseed n hn0 hn1
    let r := uRemainderWithPeriod p hu hseed n hn0 hn1
    let hr := (uQuotientWithPeriod_props p hu hseed n hn0 hn1).2.2.2.2
    u n = (η.iterWord (u q) p)[r]'hr ∧
      repWithPeriod hη p hu hseed n =
        repWithPeriod hη p hu hseed q ++
          tail η p (isTwoSidedPeriod_def η u p |>.mp hu).1 (u q) r hr := by
  obtain ⟨hp, _, _⟩ := (isTwoSidedPeriod_def η u p).mp hu
  let d := repDecompWithPeriod p hu hseed n hn0 hn1
  let q := uQuotientWithPeriod p hu hseed n hn0 hn1
  let r := uRemainderWithPeriod p hu hseed n hn0 hn1
  have hprops := uQuotientWithPeriod_props p hu hseed n hn0 hn1
  have hr : r < (η.iterWord (u q) p).length := hprops.2.2.2.2
  have hd_props := repDecomp_dvd_and_pos hu hseed hn0 hn1
  have hpk : p ≤ d.1 := Nat.le_of_dvd hd_props.2 hd_props.1
  have hlet_gt : ∀ _hkp : 0 < d.1 - p, (d.2 ⟨p, by omega⟩).2 = u q := hprops.2.2.2.1.2.1
  have hlet_eq : d.1 = p → u q = if 1 ≤ n then u 0 else u (-1) := hprops.2.2.2.1.2.2
  let seqBot : Fin p → List A × A :=
    fun j ↦ d.2 ⟨j.1, lt_of_lt_of_le j.isLt hpk⟩
  have hbot_adm : η.IsLetterAdmissibleSeq (u q) seqBot := by
    by_cases hkp_pos : 0 < d.1 - p
    · rw [← hlet_gt hkp_pos]
      have hp_lt : p < d.1 := by omega
      by_cases hn : 1 ≤ n
      · exact isLetterAdmissibleSeq_slice_bot hp_lt
          (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
      · exact isLetterAdmissibleSeq_slice_bot hp_lt
          (repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)).2.2.1
    · have hd_eq : d.1 = p := by omega
      rw [hlet_eq hd_eq]
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]
        exact isLetterAdmissibleSeq_cast hd_eq (repDecompWithPeriod_spec_pos hu hseed hn).2.2.1
      · have hnot : ¬ (1 : ℤ) ≤ n := by omega
        simp only [hnot, ↓reduceIte]
        exact isLetterAdmissibleSeq_cast hd_eq
          (repDecompWithPeriod_spec_neg hu hseed (n := n) (by omega)).2.2.1
  have htail_eq : tail η p hp (u q) r hr = admissibleDigits seqBot hbot_adm :=
    tail_eq_admissibleDigits_of_sum_eq η p hp (u q) r hr hbot_adm rfl
  have hun : u n = (d.2 ⟨0, hd_props.2⟩).2 := repDecomp_head_eq p hu hseed hn0 hn1
  have hget_iter : (η.iterWord (u q) p)[r]'hr = (d.2 ⟨0, hd_props.2⟩).2 := by
    have hpref := η.admissibleWord_prefix_iterWord hp hbot_adm
    rcases hpref with ⟨t, ht⟩
    have hget := congrArg (·[r]?) ht
    have hlen : (η.admissibleWord seqBot).length = r := length_admissibleWord _ _
    rw [List.getElem?_append_left (by simp [hlen]),
      List.getElem?_append_right (by rw [hlen]),
      hlen, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hr,
      Option.some.injEq] at hget
    exact hget.symm
  refine ⟨hun.trans hget_iter.symm, ?_⟩
  rw [htail_eq]
  by_cases hkp_pos : 0 < d.1 - p
  · by_cases hn : 1 ≤ n
    · exact repWithPeriod_recurrence_pos hη p hu hseed hn hn0 hn1 hkp_pos hbot_adm
    · exact repWithPeriod_recurrence_neg hη p hu hseed (by omega) hn0 hn1 hkp_pos hbot_adm
  · have hd_eq : d.1 = p := by omega
    by_cases hn : 1 ≤ n
    · have hq0 : uQuotientWithPeriod p hu hseed n hn0 hn1 = 0 := by
        rw [uQuotientWithPeriod_eq_pos hu hseed hn hn0 hn1,
          admissibleLengthSum_eq_zero_of_eq hd_eq]
        rfl
      rw [hq0, repWithPeriod_zero, List.singleton_append, repWithPeriod_def]
      simp only [hn0, hn1, hn, ↓reduceDIte]
      congr 1
      exact admissibleDigits_eq_of_heq hd_eq _ _ fun _ ↦ rfl
    · have hnot : ¬ (1 : ℤ) ≤ n := by omega
      have hq1 : uQuotientWithPeriod p hu hseed n hn0 hn1 = -1 := by
        rw [uQuotientWithPeriod_eq_neg hu hseed (by omega) hn0 hn1,
          admissibleLengthSum_eq_zero_of_eq hd_eq,
          show d.1 - p = 0 by omega, iterWord_zero, List.length_singleton]
        norm_num
      rw [hq1, repWithPeriod_neg_one, List.singleton_append, repWithPeriod_def]
      simp only [hn0, hn1, hnot, ↓reduceDIte]
      congr 1
      exact admissibleDigits_eq_of_heq hd_eq _ _ fun _ ↦ rfl

/-- Canonical-period recurrence relations for `rep` at the minimal period of `u`. -/
theorem rep_recurrence {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    let q := uQuotient hu hseed n hn0 hn1
    let r := uRemainder hu hseed n hn0 hn1
    let hr := (uQuotient_props hu hseed n hn0 hn1).2.2.2
    u n = (η.iterWord (u q) (twoSidedPeriod η hu))[r]'hr ∧
      rep hη hu hseed n =
        rep hη hu hseed q ++
          tail η (twoSidedPeriod η hu) (twoSidedPeriod_pos η hu) (u q) r hr := by
  have h := repWithPeriod_recurrence hη (twoSidedPeriod η hu)
    (isTwoSidedPeriod_twoSidedPeriod η hu) hseed hn0 hn1
  simpa only [← rep_def, ← uQuotient_def, ← uRemainder_def] using h

end RecurrenceLemma

end Papers.arxiv_2302_14481

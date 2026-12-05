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

public import Papers.arxiv_2302_14481.TotalOrder

/-!
# Computational Verification Helpers for Concrete Dumont–Thomas Examples

Reusable decomposition characterizations and decidable table checkers used to certify concrete
`tail`, `rep`, and `pad` values in Section 3.1 (Example 3.10), Section 4 (Example 4.6), Section 5
(Table 1), and Section 7 (Example 7.4) of Labbé–Lepšová (`arXiv:2302.14481`).

## Main declarations

* `repWithPeriod_pos_eq_of_decomp`, `repWithPeriod_neg_eq_of_decomp`, `rep_eq_repWithPeriod`,
  `repZd_eq_repZdWithPeriod`.
* `iterLenFun`, `digitsValidNat`, `digitsSumNat`, `checkTailNat`, `checkRepNat`,
  `tail_eq_of_checkTailNat`, `tail_table_of_check`, `repWithPeriod_of_checkRepNat`,
  `rep_table_of_check`.

## Source correspondence

Supports computational certification of concrete tables in `main.tex`
Example 3.10, Example 4.6, Section 5 Table 1, and Example 7.4 directly from Theorems 4.1–4.2 and
Definition 4.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section DigitVerificationHelpers

/-- Kernel-computable length table `|(η^k)(a)|` for a letter-image function `f : A → List A`. -/
@[expose] def iterLenFun {A : Type*} (f : A → List A) : ℕ → A → ℕ
  | 0, _ => 1
  | k + 1, a => ((f a).map (iterLenFun f k)).sum

private lemma length_expand_eq_sum_iterLenFun {A : Type*} {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) :
    ∀ k : ℕ, (∀ a : A, (η.iterWord a k).length = iterLenFun f k a) ∧
      ∀ w : List A, ((η.pow k).expand w).length = (w.map (iterLenFun f k)).sum
  | 0 => by
    refine ⟨fun a ↦ by simp [iterLenFun], fun w ↦ ?_⟩
    induction w with
    | nil => simp
    | cons a w ih => simp [iterLenFun, ih, Nat.add_comm]
  | k + 1 => by
    have ih := (length_expand_eq_sum_iterLenFun hmap k).2
    have hexp : ∀ w : List A,
        ((η.pow (k + 1)).expand w).length = (w.map (iterLenFun f (k + 1))).sum := by
      intro w
      induction w with
      | nil => simp
      | cons a w ihw =>
        rw [expand_cons, List.length_append, List.map_cons, List.sum_cons, ihw]
        congr 1
        rw [WordMorphism.pow_add, WordMorphism.pow_one, comp_mapLetter, ih, hmap a, iterLenFun]
    refine ⟨fun a ↦ ?_, hexp⟩
    rw [iterWord_def, hexp [a], List.map_singleton, List.sum_singleton]

/-- Relates `(η.iterWord a k).length` to `iterLenFun f k a` when `η.mapLetter = f`. -/
theorem length_iterWord_eq_iterLenFun {A : Type*} {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) (a : A) (k : ℕ) :
    (η.iterWord a k).length = iterLenFun f k a :=
  (length_expand_eq_sum_iterLenFun hmap k).1 a

private lemma length_le_length_expand_of_two_le {A : Type*} {η : WordMorphism A}
    (h2 : ∀ a : A, 2 ≤ (η.mapLetter a).length) (w : List A) :
    2 * w.length ≤ (η.expand w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h2 a
    simp only [expand_cons, List.length_append, List.length_cons]
    omega

private lemma two_pow_le_length_iterWord_mul {A : Type*} {η : WordMorphism A}
    {m : ℕ} (h2 : ∀ a : A, 2 ≤ ((η.pow m).mapLetter a).length) (a : A) (k : ℕ) :
    2 ^ k ≤ (η.iterWord a (m * k)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterWord_def, Nat.mul_succ, Nat.add_comm (m * k) m, WordMorphism.pow_add, expand_comp,
      ← iterWord_def]
    have hle := length_le_length_expand_of_two_le h2 (η.iterWord a (m * k))
    rw [_root_.pow_succ']
    omega

/-- Any letter is growing when some positive power `η^m` expands every letter to length `≥ 2`. -/
theorem isGrowingLetter_of_two_le_length_pow {A : Type*} {η : WordMorphism A}
    {m : ℕ} (h2 : ∀ a : A, 2 ≤ ((η.pow m).mapLetter a).length) (a : A) :
    η.IsGrowingLetter a :=
  WordMorphism.isGrowingLetter_iff.mpr fun n ↦
    ⟨m * n, Nat.lt_two_pow_self.trans_le (two_pow_le_length_iterWord_mul h2 a n)⟩

/-- Computes `η.maxImageLen` directly from a concrete function `f` equal to `η.mapLetter`. -/
theorem maxImageLen_eq_of_mapLetter {A : Type*} [Fintype A]
    {η : WordMorphism A} {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) :
    η.maxImageLen = Finset.univ.sup fun a : A ↦ (f a).length := by
  rw [WordMorphism.maxImageLen_def]
  simp only [hmap]

/-- Minimal period verification: if `u` has period `p` and no smaller `q` has
`[u(-1)] <:+ η^q(u(-1))`, then `twoSidedPeriod η hu = p`. -/
theorem twoSidedPeriod_eq_of_lt_not_suffix {A : Type*} {η : WordMorphism A}
    {u : ℤ → A} {p : ℕ} (hp : IsTwoSidedPeriod η u p)
    (hmin : ∀ q : ℕ, 0 < q → q < p → ¬ ([u (-1)] <:+ (η.pow q).mapLetter (u (-1))))
    {hu : IsTwoSidedPeriodic η u} :
    twoSidedPeriod η hu = p := by
  have hle : twoSidedPeriod η hu ≤ p := twoSidedPeriod_le η hu hp
  have hpos : 0 < twoSidedPeriod η hu := twoSidedPeriod_pos η hu
  by_contra hne
  have hlt : twoSidedPeriod η hu < p := Nat.lt_of_le_of_ne hle hne
  exact hmin (twoSidedPeriod η hu) hpos hlt
    (by simpa using (isTwoSidedPeriod_twoSidedPeriod η hu).left.suffix_pow)

/-- Decomposition characterization for `repWithPeriod` at `n ≥ 1`: supplying any
valid `k`-step `u 0`-admissible decomposition with `p ∣ k`, a nonempty top `p`-block, and length
sum `n.toNat` directly computes `repWithPeriod`. -/
theorem repWithPeriod_pos_eq_of_decomp {A : Type*} [Fintype A]
    {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : 1 ≤ n)
    {k : ℕ} (hk_dvd : p ∣ k) (hk_pos : 0 < k) {seq : Fin k → List A × A}
    (hseq : η.IsLetterAdmissibleSeq (u 0) seq)
    (hne : ∃ i : Fin k, k - p ≤ i.1 ∧ (seq i).1 ≠ [])
    (hsum : η.admissibleLengthSum seq = n.toNat) :
    repWithPeriod hη p hu hseed n = digitZero hη :: admissibleDigits seq hseq := by
  have hinf : List.infPrefix (fun t : ℕ ↦ u t) n.toNat = η.admissibleWord seq := by
    obtain ⟨ℓ, hℓ⟩ := hk_dvd
    have hinf_full := hu.right.infPrefix_iterWord_mul ℓ
    simp only [Nat.cast_zero] at hinf_full
    rw [← hℓ] at hinf_full
    have hpref := (List.prefix_append _ _).trans (η.admissibleWord_prefix_iterWord hk_pos hseq)
    have hlen_le : n.toNat ≤ (η.iterWord (u 0) k).length := by
      rw [← hsum]
      exact (η.admissibleLengthSum_lt_iterWord hk_pos hseq).le
    rcases hpref with ⟨t, ht⟩
    have hlen_w : (η.admissibleWord seq).length = n.toNat := by
      rw [length_admissibleWord, hsum]
    have htake' := congrArg (List.take (η.admissibleWord seq).length) ht
    rw [List.take_left' rfl, hlen_w, ← hinf_full, List.infPrefix_take,
      Nat.min_eq_left hlen_le] at htake'
    exact htake'.symm
  have hsp := repDecompWithPeriod_spec_pos hu hseed hn
  have huniq : repDecompWithPeriod p hu hseed n (by omega) (by omega) = ⟨k, seq⟩ :=
    (existsUnique_dumontThomas_right_period (isGrowingSeed_iff.mp hseed).2 hu.right rfl
      (by omega : 1 ≤ n.toNat)).unique
      ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
      ⟨hk_dvd, hk_pos, hseq, hne, hinf⟩
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  simp only [repWithPeriod_def, h0, h1, hn, ↓reduceDIte]
  congr 1
  have hk_eq : (repDecompWithPeriod p hu hseed n h0 h1).1 = k := congrArg Sigma.fst huniq
  exact admissibleDigits_eq_of_decomp huniq hk_eq hsp.2.2.1 hseq
where
  admissibleDigits_eq_of_decomp {η : WordMorphism A} {x : A} {k₁ k₂ : ℕ}
      {seq₁ : Fin k₁ → List A × A} {seq₂ : Fin k₂ → List A × A}
      (heq : (⟨k₁, seq₁⟩ : Σ k : ℕ, Fin k → List A × A) = ⟨k₂, seq₂⟩) (hk : k₁ = k₂)
      (h₁ : η.IsLetterAdmissibleSeq x seq₁) (h₂ : η.IsLetterAdmissibleSeq x seq₂) :
      admissibleDigits seq₁ h₁ = admissibleDigits seq₂ h₂ := by
    subst hk
    cases heq
    rfl

/-- Decomposition characterization for `repWithPeriod` at `n ≤ -2`: supplying any
valid `k`-step `u (-1)`-admissible decomposition with `p ∣ k`, the non-maximal top `p`-block
condition, and length sum `|η^k(u (-1))| + n` directly computes `repWithPeriod`. -/
theorem repWithPeriod_neg_eq_of_decomp {A : Type*} [Fintype A]
    {η : WordMorphism A} (hη : η.IsSubstitution) {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u) {n : ℤ} (hn : n ≤ -2)
    {k : ℕ} (hk_dvd : p ∣ k) (hk_pos : 0 < k) (hpk : 0 < p ∧ p ≤ k)
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq (u (-1)) seq)
    (hcond : η.admissibleWord (fun j : Fin p ↦ seq ⟨k - p + j.1, by omega⟩) ++
      [(seq ⟨k - p, by omega⟩).2] ≠ η.iterWord (u (-1)) p)
    (hsum : η.admissibleLengthSum seq + (-n).toNat = (η.iterWord (u (-1)) k).length) :
    repWithPeriod hη p hu hseed n = digitOne hη :: admissibleDigits seq hseq := by
  have hle : -((η.iterWord (u (-1)) k).length : ℤ) ≤ n := by omega
  have hslice : (leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
      (η.iterWord (u (-1)) k).length).take ((η.iterWord (u (-1)) k).length - (-n).toNat) =
      η.admissibleWord seq := by
    obtain ⟨ℓ, hℓ⟩ := hk_dvd
    have hleft := hu.left.leftSlice_iterWord_mul ℓ
    change leftSlice (fun j : { i : ℤ // i < 0 } ↦ u j.1)
      (η.iterWord (u (-1)) (p * ℓ)).length = η.iterWord (u (-1)) (p * ℓ) at hleft
    rw [← hℓ] at hleft
    have hpref := (List.prefix_append _ _).trans (η.admissibleWord_prefix_iterWord hk_pos hseq)
    rcases hpref with ⟨t, ht⟩
    have htake := congrArg (List.take (η.admissibleWord seq).length) ht
    rw [List.take_left' rfl] at htake
    have hlen_sub : (η.iterWord (u (-1)) k).length - (-n).toNat =
        (η.admissibleWord seq).length := by
      rw [length_admissibleWord]
      omega
    rw [hleft, hlen_sub]
    exact htake.symm
  have hsp := repDecompWithPeriod_spec_neg hu hseed hn
  have huniq : repDecompWithPeriod p hu hseed n (by omega) (by omega) = ⟨k, seq⟩ :=
    (existsUnique_dumontThomas_left_period (isGrowingSeed_iff.mp hseed).1 hu.left rfl
      hn).unique
      ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
      ⟨hk_dvd, hk_pos, hseq, ⟨hpk, hcond⟩, ⟨hle, hslice⟩⟩
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  simp only [repWithPeriod_def, h0, h1, hnot, ↓reduceDIte]
  congr 1
  have hk_eq : (repDecompWithPeriod p hu hseed n h0 h1).1 = k := congrArg Sigma.fst huniq
  exact repWithPeriod_pos_eq_of_decomp.admissibleDigits_eq_of_decomp huniq hk_eq hsp.2.2.1 hseq

/-- Specializes canonical `rep` to `repWithPeriod` at the proved minimal period `p`. -/
theorem rep_eq_repWithPeriod {A : Type*} [Fintype A] {η : WordMorphism A}
    (hη : η.IsSubstitution) {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) {p : ℕ} (hp : IsTwoSidedPeriod η u p)
    (hper : twoSidedPeriod η hu = p) (n : ℤ) :
    rep hη hu hseed n = repWithPeriod hη p hp hseed n := by
  rw [rep_def]
  subst hper
  rfl

/-- Specializes canonical `repZd` to `repZdWithPeriod` at the proved minimal period `p`. -/
theorem repZd_eq_repZdWithPeriod {d : ℕ} {A : Type*} [Fintype A] {η : WordMorphism A}
    (hη : η.IsSubstitution) {u : ℤ → A} (hu : IsTwoSidedPeriodic η u)
    (hseed : IsGrowingSeed η u) {p : ℕ} (hp : IsTwoSidedPeriod η u p)
    (hper : twoSidedPeriod η hu = p) (n : Fin d → ℤ) :
    repZd hη hu hseed n = repZdWithPeriod hη p (fun _ ↦ hp) (fun _ ↦ hseed) n := by
  rw [repZd_def]
  subst hper
  rfl

/-- Boolean validity check for an MSD-first digit list against automaton transitions `f`. -/
@[expose] def digitsValidNat {A : Type*} (f : A → List A) : A → List ℕ → Bool
  | _, [] => true
  | x, d :: v => d < (f x).length && digitsValidNat f ((f x)[d]?.getD x) v

private def digitPairsList {A : Type*} (f : A → List A) : A → List ℕ → List (List A × A)
  | _, [] => []
  | x, d :: v =>
    let w := f x
    let a' := w[d]?.getD x
    (w.take d, a') :: digitPairsList f a' v

private lemma length_digitPairsList {A : Type*} (f : A → List A) (x : A) (v : List ℕ) :
    (digitPairsList f x v).length = v.length := by
  induction v generalizing x with
  | nil => rfl
  | cons _ _ ih => simp [digitPairsList, ih]

private def seqOfDigits {A : Type*} (f : A → List A) (x : A) (v : List ℕ)
    (i : Fin v.length) : List A × A :=
  (digitPairsList f x v).reverse[i.1]'(by simp [length_digitPairsList])

private lemma seqOfDigits_castSucc {A : Type*} (f : A → List A) (x : A) (d : ℕ) (v : List ℕ)
    (i : Fin v.length) :
    seqOfDigits f x (d :: v) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ =
      seqOfDigits f ((f x)[d]?.getD x) v i := by
  simp only [seqOfDigits, digitPairsList, List.reverse_cons]
  exact List.getElem_append_left (by simp [length_digitPairsList])

private lemma seqOfDigits_last {A : Type*} (f : A → List A) (x : A) (d : ℕ) (v : List ℕ) :
    seqOfDigits f x (d :: v) ⟨v.length, Nat.lt_succ_self v.length⟩ =
      ((f x).take d, (f x)[d]?.getD x) := by
  have hlen : (digitPairsList f ((f x)[d]?.getD x) v).reverse.length = v.length := by
    simp [length_digitPairsList]
  simp only [seqOfDigits, digitPairsList, List.reverse_cons]
  refine Eq.trans (List.getElem_append_right hlen.le) ?_
  simp [hlen]

private lemma isLetterAdmissibleSeq_seqOfDigits {A : Type*} {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) (x : A) (v : List ℕ)
    (hval : digitsValidNat f x v = true) :
    η.IsLetterAdmissibleSeq x (seqOfDigits f x v) := by
  induction v generalizing x with
  | nil =>
    exact isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i _ ↦ Fin.elim0 i,
      fun h ↦ by simp at h⟩
  | cons d v ih =>
    simp only [digitsValidNat, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨hd, hval'⟩
    let a' := (f x)[d]?.getD x
    have ha' : a' = (f x)[d]'hd := by
      simp [a', List.getElem?_eq_getElem hd]
    have hpref_top : (f x).take d ++ [a'] <+: η.mapLetter x := by
      rw [hmap x, ha']
      have htake : (f x).take (d + 1) = (f x).take d ++ [(f x)[d]'hd] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some]
      rw [← htake]
      exact List.take_prefix (d + 1) (f x)
    have hih := ih a' hval'
    have hih_a := isAdmissibleSeq_iff.mp (isLetterAdmissibleSeq_iff.mp hih).1
    have hih_t := (isLetterAdmissibleSeq_iff.mp hih).2
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · by_cases hiv : i.1 + 1 < v.length
      · have h1 : seqOfDigits f x (d :: v) i = seqOfDigits f a' v ⟨i.1, by omega⟩ := by
          have hi1 : i = ⟨i.1, Nat.lt_succ_of_lt (by omega : i.1 < v.length)⟩ := Fin.ext rfl
          exact (congrArg (seqOfDigits f x (d :: v)) hi1).trans
            (seqOfDigits_castSucc f x d v ⟨i.1, by omega⟩)
        have h2 : seqOfDigits f x (d :: v) ⟨i.1 + 1, hi⟩ =
            seqOfDigits f a' v ⟨i.1 + 1, hiv⟩ := by
          have hi2 : (⟨i.1 + 1, hi⟩ : Fin (d :: v).length) =
              ⟨i.1 + 1, Nat.lt_succ_of_lt hiv⟩ := Fin.ext rfl
          exact (congrArg (seqOfDigits f x (d :: v)) hi2).trans
            (seqOfDigits_castSucc f x d v ⟨i.1 + 1, hiv⟩)
        rw [h1, h2]
        exact hih_a ⟨i.1, by omega⟩ hiv
      · simp only [List.length_cons] at hi
        have hv_pos : 0 < v.length := by omega
        have hil : i.1 = v.length - 1 := by omega
        have hlt_v : v.length - 1 < v.length := Nat.sub_lt hv_pos Nat.zero_lt_one
        have hidx1 : i = ⟨(⟨v.length - 1, hlt_v⟩ : Fin v.length).1,
            Nat.lt_succ_of_lt hlt_v⟩ := Fin.ext hil
        have hidx2 : (⟨i.1 + 1, hi⟩ : Fin (d :: v).length) =
            ⟨v.length, Nat.lt_succ_self v.length⟩ := Fin.ext (by simp [hil]; omega)
        have h1 : seqOfDigits f x (d :: v) i = seqOfDigits f a' v ⟨v.length - 1, hlt_v⟩ :=
          (congrArg (seqOfDigits f x (d :: v)) hidx1).trans
            (seqOfDigits_castSucc f x d v ⟨v.length - 1, hlt_v⟩)
        have h2 : seqOfDigits f x (d :: v) ⟨i.1 + 1, hi⟩ = ((f x).take d, a') :=
          (congrArg (seqOfDigits f x (d :: v)) hidx2).trans (seqOfDigits_last f x d v)
        rw [h1, h2]
        exact hih_t hv_pos
    · have hidx : (⟨(d :: v).length - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ :
          Fin (d :: v).length) = ⟨v.length, Nat.lt_succ_self v.length⟩ :=
        Fin.ext (by simp)
      rw [congrArg (seqOfDigits f x (d :: v)) hidx, seqOfDigits_last]
      exact hpref_top

private lemma getElem_digitPairsList_fst_len {A : Type*} (f : A → List A) (x : A) (v : List ℕ)
    (hval : digitsValidNat f x v = true) {j : ℕ} (hj : j < v.length) :
    ((digitPairsList f x v)[j]'(by rw [length_digitPairsList]; exact hj)).1.length = v[j]'hj := by
  induction v generalizing x j with
  | nil => simp at hj
  | cons d v ih =>
    simp only [digitsValidNat, Bool.and_eq_true, decide_eq_true_eq] at hval
    cases j with
    | zero =>
      simp [digitPairsList, List.length_take, Nat.min_eq_left hval.1.le]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      exact ih ((f x)[d]?.getD x) hval.2 hj

private lemma admissibleDigits_seqOfDigits_map {A : Type*} [Fintype A]
    {η : WordMorphism A} {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a)
    (x : A) (v : List ℕ) (hval : digitsValidNat f x v = true) :
    (admissibleDigits (seqOfDigits f x v)
      (isLetterAdmissibleSeq_seqOfDigits hmap x v hval)).map Fin.val = v := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [List.getElem_map, getElem_admissibleDigits]
  have hrev := getElem_digitPairsList_fst_len f x v hval hj₂
  have hseq : seqOfDigits f x v ⟨v.length - 1 - j, by omega⟩ =
      (digitPairsList f x v)[j]'(by rw [length_digitPairsList]; exact hj₂) := by
    dsimp only [seqOfDigits]
    rw [List.getElem_reverse]
    congr 1
    rw [length_digitPairsList]
    omega
  simpa [hseq] using hrev

/-- Kernel-computable expanded length sum for a digit word `v` starting at letter `x`. -/
@[expose] def digitsSumNat {A : Type*} (f : A → List A) : A → List ℕ → ℕ
  | _, [] => 0
  | x, d :: v =>
    (((f x).take d).map (iterLenFun f v.length)).sum +
      digitsSumNat f ((f x)[d]?.getD x) v

private lemma admissibleLengthSum_seqOfDigits {A : Type*} {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) (x : A) (v : List ℕ) :
    η.admissibleLengthSum (seqOfDigits f x v) = digitsSumNat f x v := by
  induction v generalizing x with
  | nil => simp [digitsSumNat]
  | cons d v ih =>
    rw [admissibleLengthSum_succ, seqOfDigits_last]
    have hcast : (fun i : Fin v.length ↦ seqOfDigits f x (d :: v) i.castSucc) =
        seqOfDigits f ((f x)[d]?.getD x) v :=
      funext fun i ↦ seqOfDigits_castSucc f x d v i
    rw [hcast, ih ((f x)[d]?.getD x), (length_expand_eq_sum_iterLenFun hmap v.length).2]
    rfl

/-- Boolean checker verifying an entry `(n, digits)` of `tail η p hp x`. -/
@[expose] def checkTailNat {A : Type*} (f : A → List A) (p : ℕ) (x : A)
    (entry : ℕ × List ℕ) : Bool :=
  entry.2.length == p && digitsValidNat f x entry.2 && digitsSumNat f x entry.2 == entry.1

/-- Correctness of `checkTailNat` with respect to `tail`. -/
theorem tail_eq_of_checkTailNat {A : Type*} [Fintype A] {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) (p : ℕ) (hp : 0 < p) (x : A)
    {n : ℕ} {v : List (Fin η.maxImageLen)}
    (hcheck : checkTailNat f p x (n, v.map Fin.val) = true) :
    ∀ hn : n < (η.iterWord x p).length, tail η p hp x n hn = v := by
  intro hn
  simp only [checkTailNat, Bool.and_eq_true, beq_iff_eq, List.length_map] at hcheck
  rcases hcheck with ⟨⟨hlen, hval⟩, hsum⟩
  have hmap_len : (v.map Fin.val).length = p := by rw [List.length_map, hlen]
  let seq : Fin p → List A × A := fun j ↦ seqOfDigits f x (v.map Fin.val) ⟨j.1, by omega⟩
  have hseq_adm : η.IsLetterAdmissibleSeq x seq := by
    have h0 := isLetterAdmissibleSeq_seqOfDigits hmap x (v.map Fin.val) hval
    subst hmap_len
    exact h0
  have hsum_seq : η.admissibleLengthSum seq = n := by
    have h0 := admissibleLengthSum_seqOfDigits hmap x (v.map Fin.val)
    have hcast : η.admissibleLengthSum seq =
        η.admissibleLengthSum (seqOfDigits f x (v.map Fin.val)) := by
      subst hmap_len
      rfl
    rw [hcast, h0, hsum]
  rw [tail_eq_admissibleDigits_of_sum_eq η p hp x n hn hseq_adm hsum_seq]
  refine List.map_injective_iff.mpr Fin.val_injective ?_
  have hdig : admissibleDigits seq hseq_adm =
      admissibleDigits (seqOfDigits f x (v.map Fin.val))
        (isLetterAdmissibleSeq_seqOfDigits hmap x (v.map Fin.val) hval) := by
    subst hmap_len
    rfl
  rw [hdig]
  exact admissibleDigits_seqOfDigits_map hmap x (v.map Fin.val) hval

/-- Batch table verification of `tail` values via `checkTailNat`. -/
theorem tail_table_of_check {A : Type*} [Fintype A] {η : WordMorphism A}
    {f : A → List A} (hmap : ∀ a, η.mapLetter a = f a) (p : ℕ) (hp : 0 < p) (x : A)
    (L : List (ℕ × List (Fin η.maxImageLen)))
    (hcheck : (L.map (fun e ↦ (e.1, e.2.map Fin.val))).all (checkTailNat f p x) = true) :
    ∀ entry ∈ L, ∀ hn : entry.1 < (η.iterWord x p).length,
      tail η p hp x entry.1 hn = entry.2 := by
  intro entry hentry hn
  rw [List.all_eq_true] at hcheck
  have hmem : (entry.1, entry.2.map Fin.val) ∈ L.map (fun e ↦ (e.1, e.2.map Fin.val)) :=
    List.mem_map.mpr ⟨entry, hentry, rfl⟩
  exact tail_eq_of_checkTailNat hmap p hp x (hcheck _ hmem) hn

/-- Boolean checker verifying an entry `(n, digits)` of `repWithPeriod` at period `p` and seed
`x1 | x0`. -/
@[expose] def checkRepNat {A : Type*} (f : A → List A) (p : ℕ) (x0 x1 : A) :
    ℤ × List ℕ → Bool
  | (_, []) => false
  | (n, d :: v) =>
    if n = 0 then d == 0 && v == []
    else if n = -1 then d == 1 && v == []
    else if 1 ≤ n then
      d == 0 && 0 < v.length && v.length % p == 0 &&
        digitsValidNat f x0 v && (v.take p).any (· != 0) &&
        digitsSumNat f x0 v == n.toNat
    else
      n ≤ -2 && d == 1 && 0 < v.length && v.length % p == 0 &&
        digitsValidNat f x1 v &&
        digitsSumNat f x1 (v.take p) + 1 != iterLenFun f p x1 &&
        digitsSumNat f x1 v + (-n).toNat == iterLenFun f v.length x1

private lemma digitsValidNat_take {A : Type*} (f : A → List A) (x : A) (v : List ℕ) (p : ℕ)
    (hval : digitsValidNat f x v = true) : digitsValidNat f x (v.take p) = true := by
  induction p generalizing x v with
  | zero => simp [digitsValidNat]
  | succ p ih =>
    cases v with
    | nil => simp [digitsValidNat]
    | cons d v =>
      simp only [List.take_succ_cons, digitsValidNat, Bool.and_eq_true, decide_eq_true_eq]
        at hval ⊢
      exact ⟨hval.1, ih _ _ hval.2⟩

private lemma isLetterAdmissibleSeq_congr_len {A : Type*} {η : WordMorphism A} {x : A}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s : Fin k₁ → List A × A}
    (hs : η.IsLetterAdmissibleSeq x s) :
    η.IsLetterAdmissibleSeq x (fun j : Fin k₂ ↦ s ⟨j.1, hk ▸ j.isLt⟩) := by
  subst hk
  exact hs

private lemma admissibleLengthSum_congr_len {A : Type*} {η : WordMorphism A}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (s : Fin k₁ → List A × A) :
    η.admissibleLengthSum (fun j : Fin k₂ ↦ s ⟨j.1, hk ▸ j.isLt⟩) = η.admissibleLengthSum s := by
  subst hk
  rfl

private lemma admissibleDigits_congr_len {A : Type*} [Fintype A] {η : WordMorphism A} {x : A}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (s : Fin k₁ → List A × A)
    (hs : η.IsLetterAdmissibleSeq x s) :
    admissibleDigits (fun j : Fin k₂ ↦ s ⟨j.1, hk ▸ j.isLt⟩)
      (isLetterAdmissibleSeq_congr_len hk hs) =
      admissibleDigits s hs := by
  subst hk
  rfl

/-- Correctness of `checkRepNat` with respect to `repWithPeriod`. -/
theorem repWithPeriod_of_checkRepNat {A : Type*} [Fintype A]
    {η : WordMorphism A} (hη : η.IsSubstitution) {f : A → List A}
    (hmap : ∀ a, η.mapLetter a = f a) {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriod η u p) (hseed : IsGrowingSeed η u)
    {n : ℤ} {w : List (Fin η.maxImageLen)}
    (hcheck : checkRepNat f p (u 0) (u (-1)) (n, w.map Fin.val) = true) :
    repWithPeriod hη p hu hseed n = w := by
  rcases w with _ | ⟨d, v⟩
  · simp [checkRepNat] at hcheck
  · simp only [List.map_cons, checkRepNat] at hcheck
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.map_eq_nil_iff] at hcheck
      rcases hcheck with ⟨hd, rfl⟩
      rw [repWithPeriod_zero]
      exact congrArg (· :: []) (Fin.ext (by simp [hd]))
    · by_cases h1 : n = -1
      · subst h1
        simp only [h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.map_eq_nil_iff] at hcheck
        rcases hcheck with ⟨hd, rfl⟩
        rw [repWithPeriod_neg_one]
        exact congrArg (· :: []) (Fin.ext (by simp [hd]))
      · have hp : 0 < p := (isTwoSidedPeriod_def η u p).mp hu |>.1
        by_cases hpos : 1 ≤ n
        · simp only [h0, h1, hpos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.length_map] at hcheck
          rcases hcheck with ⟨⟨⟨⟨⟨hd, hv_pos⟩, hv_dvd⟩, hval⟩, hany⟩, hsum⟩
          have hseq := isLetterAdmissibleSeq_seqOfDigits hmap (u 0) (v.map Fin.val) hval
          have hdvd : p ∣ (v.map Fin.val).length := by
            rw [List.length_map]
            exact Nat.dvd_of_mod_eq_zero hv_dvd
          have hne : ∃ i : Fin (v.map Fin.val).length,
              (v.map Fin.val).length - p ≤ i.1 ∧
                (seqOfDigits f (u 0) (v.map Fin.val) i).1 ≠ [] := by
            rw [List.any_eq_true] at hany
            rcases hany with ⟨m, hm_mem, hm_ne⟩
            have hm_ne' : m ≠ 0 := by simpa using hm_ne
            obtain ⟨j, hj, hjm⟩ := List.mem_iff_getElem.mp hm_mem
            have hjp : j < p := by
              rw [List.length_take] at hj
              omega
            have hj_len : j < (v.map Fin.val).length := by
              rw [List.length_take] at hj
              omega
            refine ⟨⟨(v.map Fin.val).length - 1 - j, by omega⟩, by dsimp only; omega, ?_⟩
            have hget := getElem_digitPairsList_fst_len f (u 0) (v.map Fin.val) hval hj_len
            have hrev : seqOfDigits f (u 0) (v.map Fin.val)
                ⟨(v.map Fin.val).length - 1 - j, by omega⟩ =
                (digitPairsList f (u 0) (v.map Fin.val))[j]'(by
                  rw [length_digitPairsList]; exact hj_len) := by
              dsimp only [seqOfDigits]
              rw [List.getElem_reverse]
              congr 1
              rw [length_digitPairsList]
              omega
            intro hnil
            rw [hrev] at hnil
            rw [hnil, List.length_nil] at hget
            have hv_take : ((v.map Fin.val).take p)[j]'hj = (v.map Fin.val)[j]'hj_len :=
              List.getElem_take
            rw [← hv_take, hjm] at hget
            exact hm_ne' hget.symm
          have hsum' : η.admissibleLengthSum (seqOfDigits f (u 0) (v.map Fin.val)) = n.toNat := by
            rw [admissibleLengthSum_seqOfDigits hmap, hsum]
          have hrep := repWithPeriod_pos_eq_of_decomp hη hu hseed hpos hdvd
            (by rw [List.length_map]; exact hv_pos) hseq hne hsum'
          rw [hrep]
          refine congrArg₂ List.cons (Fin.ext (by simp [hd])) ?_
          refine List.map_injective_iff.mpr Fin.val_injective ?_
          exact admissibleDigits_seqOfDigits_map hmap (u 0) (v.map Fin.val) hval
        · simp only [h0, h1, hpos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.length_map, bne_iff_ne, ne_eq] at hcheck
          rcases hcheck with ⟨⟨⟨⟨⟨⟨hn2, hd⟩, hv_pos⟩, hv_dvd⟩, hval⟩, hcond⟩, hsum⟩
          have hseq := isLetterAdmissibleSeq_seqOfDigits hmap (u (-1)) (v.map Fin.val) hval
          have hdvd : p ∣ (v.map Fin.val).length := by
            rw [List.length_map]
            exact Nat.dvd_of_mod_eq_zero hv_dvd
          have hv_le : p ≤ v.length := Nat.le_of_dvd hv_pos (Nat.dvd_of_mod_eq_zero hv_dvd)
          have hpk_le : p ≤ (v.map Fin.val).length := by
            rw [List.length_map]
            exact hv_le
          let seqTop : Fin p → List A × A := fun j ↦
            seqOfDigits f (u (-1)) (v.map Fin.val) ⟨(v.map Fin.val).length - p + j.1, by omega⟩
          have htop_adm : η.IsLetterAdmissibleSeq (u (-1)) seqTop :=
            isLetterAdmissibleSeq_slice_top hpk_le hseq
          have htake_eq : admissibleDigits seqTop htop_adm =
              (admissibleDigits (seqOfDigits f (u (-1)) (v.map Fin.val)) hseq).take p := by
            refine List.ext_getElem (by simp [hv_le]) fun j hj₁ hj₂ ↦ ?_
            have hj : j < p := by simpa using hj₁
            rw [List.getElem_take]
            apply Fin.ext
            rw [getElem_admissibleDigits, getElem_admissibleDigits]
            have hidx_eq : (⟨(v.map Fin.val).length - p + (p - 1 - j), by omega⟩ :
                Fin (v.map Fin.val).length) =
                ⟨(v.map Fin.val).length - 1 - j, by omega⟩ := by
              ext; simp; omega
            simp only [seqTop]
            rw [hidx_eq]
          let vTake := (v.map Fin.val).take p
          have hvTake_len : vTake.length = p := by
            simp [vTake, List.length_take, hv_le]
          have hval_take := digitsValidNat_take f (u (-1)) (v.map Fin.val) p hval
          let seq2 : Fin p → List A × A := fun j ↦
            seqOfDigits f (u (-1)) vTake ⟨j.1, hvTake_len.symm ▸ j.isLt⟩
          have hseq2_adm : η.IsLetterAdmissibleSeq (u (-1)) seq2 :=
            isLetterAdmissibleSeq_congr_len hvTake_len
              (isLetterAdmissibleSeq_seqOfDigits hmap (u (-1)) vTake hval_take)
          have hsum_top_eq : η.admissibleLengthSum seqTop = digitsSumNat f (u (-1)) vTake := by
            have h1' : η.admissibleLengthSum seqTop < (η.iterWord (u (-1)) p).length :=
              η.admissibleLengthSum_lt_iterWord hp htop_adm
            have h2' : η.admissibleLengthSum seq2 < (η.iterWord (u (-1)) p).length :=
              η.admissibleLengthSum_lt_iterWord hp hseq2_adm
            have hsum2 : η.admissibleLengthSum seq2 = digitsSumNat f (u (-1)) vTake :=
              (admissibleLengthSum_congr_len hvTake_len (seqOfDigits f (u (-1)) vTake)).trans
                (admissibleLengthSum_seqOfDigits hmap (u (-1)) vTake)
            have ht1 : tail η p hp (u (-1)) (η.admissibleLengthSum seqTop) h1' =
                admissibleDigits seqTop htop_adm :=
              tail_eq_admissibleDigits_of_sum_eq η p hp (u (-1)) _ h1' htop_adm rfl
            have ht2 : tail η p hp (u (-1)) (η.admissibleLengthSum seq2) h2' =
                admissibleDigits seq2 hseq2_adm :=
              tail_eq_admissibleDigits_of_sum_eq η p hp (u (-1)) _ h2' hseq2_adm rfl
            have hm1 : (admissibleDigits seqTop htop_adm).map Fin.val = vTake := by
              rw [htake_eq, List.map_take,
                admissibleDigits_seqOfDigits_map hmap (u (-1)) (v.map Fin.val) hval]
            have hm2 : (admissibleDigits seq2 hseq2_adm).map Fin.val = vTake := by
              rw [admissibleDigits_congr_len hvTake_len (seqOfDigits f (u (-1)) vTake)
                (isLetterAdmissibleSeq_seqOfDigits hmap (u (-1)) vTake hval_take)]
              exact admissibleDigits_seqOfDigits_map hmap (u (-1)) vTake hval_take
            have hdig_eq : admissibleDigits seqTop htop_adm = admissibleDigits seq2 hseq2_adm :=
              List.map_injective_iff.mpr Fin.val_injective (hm1.trans hm2.symm)
            have htail_eq : tail η p hp (u (-1)) (η.admissibleLengthSum seqTop) h1' =
                tail η p hp (u (-1)) (η.admissibleLengthSum seq2) h2' :=
              ht1.trans (hdig_eq.trans ht2.symm)
            rw [tail_eq_iff] at htail_eq
            exact htail_eq.trans hsum2
          have hcond_seq : η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2] ≠
              η.iterWord (u (-1)) p := by
            intro heq
            have hlen := congrArg List.length heq
            rw [List.length_append, List.length_singleton, length_admissibleWord,
              hsum_top_eq, length_iterWord_eq_iterLenFun hmap] at hlen
            exact hcond hlen
          have hsum' : η.admissibleLengthSum (seqOfDigits f (u (-1)) (v.map Fin.val)) + (-n).toNat =
              (η.iterWord (u (-1)) (v.map Fin.val).length).length := by
            rw [admissibleLengthSum_seqOfDigits hmap, length_iterWord_eq_iterLenFun hmap,
              List.length_map]
            exact hsum
          have hrep := repWithPeriod_neg_eq_of_decomp hη hu hseed hn2 hdvd
            (by rw [List.length_map]; exact hv_pos) ⟨hp, hpk_le⟩ hseq hcond_seq hsum'
          rw [hrep]
          refine congrArg₂ List.cons (Fin.ext (by simp [hd])) ?_
          refine List.map_injective_iff.mpr Fin.val_injective ?_
          exact admissibleDigits_seqOfDigits_map hmap (u (-1)) (v.map Fin.val) hval

/-- Batch table verification of canonical `rep` values via `checkRepNat`. -/
theorem rep_table_of_check {A : Type*} [Fintype A]
    {η : WordMorphism A} (hη : η.IsSubstitution) {f : A → List A}
    (hmap : ∀ a, η.mapLetter a = f a) {u : ℤ → A}
    (hu : IsTwoSidedPeriodic η u) (hseed : IsGrowingSeed η u)
    {p : ℕ} (hp : IsTwoSidedPeriod η u p) (hper : twoSidedPeriod η hu = p)
    (L : List (ℤ × List (Fin η.maxImageLen)))
    (hcheck : (L.map (fun e ↦ (e.1, e.2.map Fin.val))).all
      (checkRepNat f p (u 0) (u (-1))) = true) :
    ∀ entry ∈ L, rep hη hu hseed entry.1 = entry.2 := by
  intro entry hentry
  rw [rep_eq_repWithPeriod hη hu hseed hp hper]
  rw [List.all_eq_true] at hcheck
  have hmem : (entry.1, entry.2.map Fin.val) ∈ L.map (fun e ↦ (e.1, e.2.map Fin.val)) :=
    List.mem_map.mpr ⟨entry, hentry, rfl⟩
  exact repWithPeriod_of_checkRepNat hη hmap hp hseed (hcheck _ hmem)

end DigitVerificationHelpers

end Papers.arxiv_2302_14481

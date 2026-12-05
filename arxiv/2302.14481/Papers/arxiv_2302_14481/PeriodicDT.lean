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

public import Papers.arxiv_2302_14481.AutomatonTail

/-!
# Generalized Dumont–Thomas Theorems for Periodic Points

Formalization of Theorems 4.1 and 4.2 of Labbé–Lepšová (`arXiv:2302.14481`), extending the
Dumont–Thomas numeration theorem from fixed points to right-infinite and left-infinite periodic
points of substitutions, together with interval block bounds and admissible-sequence slicing
utilities.

## Source correspondence

Corresponds to `main.tex` Section 4 (first half):
* Theorem 4.1 (`thm:dumont-thomas-right-p`, L1017–1069) & Equation (4.1):
  `rightPeriod_block_bounds`, `existsUnique_dumontThomas_right_period`.
* Theorem 4.2 (`thm:dumont-thomas-for-left-side-p`, L1075–1134) & Equations (4.2)–(4.4):
  `leftPeriod_block_bounds`, `existsUnique_dumontThomas_left_period`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section AdmissibleSliceHelpers

variable {A : Type*}

/-- Reindexing an admissible word across an equality of lengths preserves `admissibleWord`. -/
theorem admissibleWord_cast {η : WordMorphism A} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f : Fin m₁ → List A × A) :
    η.admissibleWord f = η.admissibleWord (fun j : Fin m₂ ↦ f (Fin.cast hm.symm j)) := by
  subst hm
  rfl

/-- Reindexing an admissible sequence across an equality of lengths preserves
`admissibleLengthSum`. -/
theorem admissibleLengthSum_cast {η : WordMorphism A} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f : Fin m₁ → List A × A) :
    η.admissibleLengthSum f =
      η.admissibleLengthSum (fun j : Fin m₂ ↦ f (Fin.cast hm.symm j)) := by
  subst hm
  rfl

/-- Reindexing an `a`-admissible sequence across an equality of lengths preserves
`admissibleDigits`. -/
theorem admissibleDigits_cast [Fintype A] {η : WordMorphism A} {a : A} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f : Fin m₁ → List A × A) (hf : η.IsLetterAdmissibleSeq a f)
    (hf' : η.IsLetterAdmissibleSeq a (fun j : Fin m₂ ↦ f (Fin.cast hm.symm j))) :
    admissibleDigits f hf = admissibleDigits _ hf' := by
  subst hm
  rfl

/-- Reindexing an `a`-admissible sequence across `k = m` preserves `IsLetterAdmissibleSeq`. -/
theorem isLetterAdmissibleSeq_cast {η : WordMorphism A} {a : A} {k m : ℕ} (hm : k = m)
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq a (fun j : Fin m ↦ seq ⟨j.1, by omega⟩) := by
  subst hm
  exact hseq

/-- The top slice of length `m ≤ k` of an `a`-admissible sequence is `a`-admissible. -/
theorem isLetterAdmissibleSeq_slice_top {η : WordMorphism A} {a : A} {k m : ℕ} (hm : m ≤ k)
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq a (fun j : Fin m ↦ seq ⟨(k - m) + j.1, by omega⟩) := by
  have hk_split : k = (k - m) + m := by omega
  let seq' : Fin ((k - m) + m) → List A × A := fun j ↦ seq ⟨j.1, by omega⟩
  have hseq' : η.IsLetterAdmissibleSeq a seq' := isLetterAdmissibleSeq_cast hk_split hseq
  simpa [seq'] using hseq'.top_shift

/-- The bottom slice of length `m < k` of an `a`-admissible sequence is
`(seq ⟨m, hm⟩).2`-admissible. -/
theorem isLetterAdmissibleSeq_slice_bot {η : WordMorphism A} {a : A} {k m : ℕ} (hm : m < k)
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq (seq ⟨m, hm⟩).2 (fun j : Fin m ↦ seq ⟨j.1, by omega⟩) := by
  have h1 := (isLetterAdmissibleSeq_iff.mp hseq).1
  have h1' := isAdmissibleSeq_iff.mp h1
  refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun hm0 ↦ ?_⟩
  · exact h1' ⟨i.1, by omega⟩ (by simp; omega)
  · have hstep := h1' ⟨m - 1, by omega⟩ (by simp; omega)
    have hid : (⟨(m - 1) + 1, by omega⟩ : Fin k) = ⟨m, hm⟩ := by ext; simp; omega
    rwa [hid] at hstep

/-- Splitting `admissibleWord seq` at `p ≤ k` into `η^p(top) ++ bottom`. -/
theorem admissibleWord_split_add {η : WordMorphism A} {k p : ℕ} (hpk : p ≤ k)
    (seq : Fin k → List A × A) :
    η.admissibleWord seq =
      (η.pow p).expand (η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨p + j.1, by omega⟩)) ++
        η.admissibleWord (fun j : Fin p ↦ seq ⟨j.1, by omega⟩) := by
  have hk_split : k = p + (k - p) := by omega
  rw [admissibleWord_cast hk_split seq, admissibleWord_add]
  rfl

/-- Splitting `admissibleWord seq` at `k - p` into `η^{k-p}(top_p) ++ bottom_{k-p}`. -/
theorem admissibleWord_split_sub {η : WordMorphism A} {k p : ℕ} (hpk : p ≤ k)
    (seq : Fin k → List A × A) :
    η.admissibleWord seq =
      (η.pow (k - p)).expand
          (η.admissibleWord (fun j : Fin p ↦ seq ⟨(k - p) + j.1, by omega⟩)) ++
        η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨j.1, by omega⟩) := by
  have hk_split : k = (k - p) + p := by omega
  rw [admissibleWord_cast hk_split seq, admissibleWord_add]
  rfl

end AdmissibleSliceHelpers

section PeriodicDumontThomas

variable {A : Type*}

private lemma first_letter_eq_of_prefix_pow {η : WordMorphism A}
    {a : A} {p : ℕ} (hp : 0 < p) (hpref : [a] <+: (η.pow p).mapLetter a)
    {seq : Fin p → List A × A} (hseq : η.IsLetterAdmissibleSeq a seq)
    (htop_nil : ∀ i : Fin p, (seq i).1 = []) :
    (seq ⟨0, hp⟩).2 = a := by
  have hadm_pref := η.admissibleWord_prefix_iterWord hp hseq
  have hadm_nil : η.admissibleWord seq = [] := by
    rw [admissibleWord_def]
    simp only [List.flatMap_eq_nil_iff, List.mem_reverse, List.mem_finRange, forall_true_left]
    intro j
    rw [htop_nil j, expand_nil]
  rw [hadm_nil, List.nil_append, iterWord_eq_mapLetter_pow] at hadm_pref
  rcases hadm_pref with ⟨t₁, ht₁⟩
  rcases hpref with ⟨t₂, ht₂⟩
  have h := congrArg List.head? (ht₁.trans ht₂.symm)
  simpa using h

/-- Block length bounds `|η^{k-p}(a)| ≤ n < |η^k(a)|` for any valid right-periodic admissible
decomposition of `u_0 ⋯ u_{n-1}` with `p ∣ k` and nonempty top `p`-block. -/
theorem rightPeriod_block_bounds {η : WordMorphism A}
    {a : A} {u : ℕ → A} {p : ℕ} (hu : IsRightPeriod η u p) (hu0 : u 0 = a)
    {k : ℕ} (hp_dvd : p ∣ k) (hk_pos : 0 < k) {seq : Fin k → List A × A}
    (hseq : η.IsLetterAdmissibleSeq a seq)
    (hne : ∃ i : Fin k, k - p ≤ i.1 ∧ (seq i).1 ≠ [])
    {n : ℕ} (heq : List.infPrefix u n = η.admissibleWord seq) :
    (η.iterWord a (k - p)).length ≤ n ∧ n < (η.iterWord a k).length := by
  obtain ⟨hp, hη, heq_u⟩ := (isRightPeriod_def η u p).mp hu
  have hu' : IsRightPeriod η u p := (isRightPeriod_def η u p).mpr ⟨hp, hη, heq_u⟩
  have hpk : p ≤ k := Nat.le_of_dvd hk_pos hp_dvd
  have hpref : [a] <+: (η.pow p).mapLetter a := hu0 ▸ hu'.prefix_pow
  have hsum_eq : η.admissibleLengthSum seq = n := by
    rw [← length_admissibleWord, ← heq, List.length_infPrefix]
  have hlt : n < (η.iterWord a k).length := by
    rw [← hsum_eq]
    exact η.admissibleLengthSum_lt_iterWord hk_pos hseq
  refine ⟨?_, hlt⟩
  let seqTop : Fin p → List A × A := fun j ↦ seq ⟨(k - p) + j.1, by omega⟩
  have htop_adm : η.IsLetterAdmissibleSeq a seqTop :=
    isLetterAdmissibleSeq_slice_top hpk hseq
  let wTop : List A := η.admissibleWord seqTop
  have hwTop_ne : wTop ≠ [] := by
    obtain ⟨i, hi_ge, hi_ne⟩ := hne
    have hlen_pos : 0 < wTop.length := by
      rw [length_admissibleWord, admissibleLengthSum_def]
      let j₀ : Fin p := ⟨i.1 - (k - p), by have := i.isLt; omega⟩
      have hterm : 0 < ((η.pow j₀.1).expand (seqTop j₀).1).length := by
        have hseq_ne : (seqTop j₀).1 ≠ [] := by
          have hid : (⟨(k - p) + j₀.1, by omega⟩ : Fin k) = i := by
            ext; simp [j₀]; omega
          simpa [seqTop, hid] using hi_ne
        exact List.length_pos_of_ne_nil ((hη.pow j₀.1).expand_ne_nil_of_ne_nil hseq_ne)
      exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) (Finset.mem_univ j₀) |>.trans_lt' hterm
    exact List.ne_nil_of_length_pos hlen_pos
  have hwTop_pref_p : wTop ++ [(seqTop ⟨0, hp⟩).2] <+: η.iterWord a p :=
    η.admissibleWord_prefix_iterWord hp htop_adm
  have ha_pref_wTop : [a] <+: wTop := by
    have h1 : [a] <+: η.iterWord a p := by rwa [iterWord_eq_mapLetter_pow]
    have h2 : wTop <+: η.iterWord a p := (List.prefix_append _ _).trans hwTop_pref_p
    rcases h1 with ⟨t₁, ht₁⟩
    rcases h2 with ⟨t₂, ht₂⟩
    have ha_take : [a] = (η.iterWord a p).take 1 := by
      have := congrArg (List.take 1) ht₁
      rwa [List.take_left' (by simp)] at this
    have hw_take : wTop = (η.iterWord a p).take wTop.length := by
      have := congrArg (List.take wTop.length) ht₂
      rwa [List.take_left' (by simp)] at this
    have hw_pos : 1 ≤ wTop.length := List.length_pos_of_ne_nil hwTop_ne
    have hmin : ((η.iterWord a p).take wTop.length).take 1 = (η.iterWord a p).take 1 := by
      rw [List.take_take, Nat.min_eq_left hw_pos]
    rw [ha_take, hw_take, ← hmin]
    exact List.take_prefix _ _
  have hexp_pref : η.iterWord a (k - p) <+: (η.pow (k - p)).expand wTop := by
    rw [iterWord_def]
    exact (η.pow (k - p)).expand_prefix_of_prefix ha_pref_wTop
  have htop_len : ((η.pow (k - p)).expand wTop).length ≤ n := by
    rw [← hsum_eq, ← length_admissibleWord, admissibleWord_split_sub hpk seq, List.length_append]
    exact Nat.le_add_right _ _
  exact hexp_pref.length_le.trans htop_len

/-- Generalized Dumont–Thomas numeration theorem for a right-infinite periodic point `u` of
period `p ≥ 1` with growing initial letter `u 0 = a`. -/
theorem existsUnique_dumontThomas_right_period {η : WordMorphism A} {a : A}
    (ha : η.IsGrowingLetter a) {u : ℕ → A} {p : ℕ} (hu : IsRightPeriod η u p) (hu0 : u 0 = a)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! x : Σ k : ℕ, Fin k → List A × A,
      p ∣ x.1 ∧ 0 < x.1 ∧ η.IsLetterAdmissibleSeq a x.2 ∧
        (∃ i : Fin x.1, x.1 - p ≤ i.1 ∧ (x.2 i).1 ≠ []) ∧
        List.infPrefix u n = η.admissibleWord x.2 := by
  obtain ⟨hp, hη, heq⟩ := (isRightPeriod_def η u p).mp hu
  have hu' : IsRightPeriod η u p := (isRightPeriod_def η u p).mpr ⟨hp, hη, heq⟩
  have hpref1 : [a] <+: (η.pow p).mapLetter a := hu0 ▸ hu'.prefix_pow
  have hmono : StrictMono (fun ℓ ↦ (η.iterWord a (p * ℓ)).length) :=
    hη.strictMono_length_iterWord_pow_of_prefix ha hp hpref1
  have hex : ∃ ℓ₀ : ℕ, (η.iterWord a (p * ℓ₀)).length ≤ n ∧
      n < (η.iterWord a (p * (ℓ₀ + 1))).length := by
    obtain ⟨K, hK⟩ := (isGrowingLetter_iff.mp ha) n
    have hK_le : (η.iterWord a K).length ≤ (η.iterWord a (p * K)).length :=
      hη.length_iterWord_mono a (Nat.le_mul_of_pos_left K hp)
    let S := (Finset.range (K + 1)).filter fun ℓ ↦ (η.iterWord a (p * ℓ)).length ≤ n
    have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos K), by simpa using hn⟩
    set ℓ₀ := S.max' ⟨0, h0S⟩
    have hℓmem := Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0S⟩)
    have hℓ_lt_K : ℓ₀ < K :=
      hmono.lt_iff_lt.mp ((hℓmem.2.trans_lt hK).trans_le hK_le)
    refine ⟨ℓ₀, hℓmem.2, ?_⟩
    by_contra! hle
    have hmem : ℓ₀ + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
    have := Finset.le_max' S (ℓ₀ + 1) hmem
    omega
  obtain ⟨ℓ₀, hℓ_le, hℓ_lt⟩ := hex
  let k := p * (ℓ₀ + 1)
  have hk_pos : 0 < k := Nat.mul_pos hp (Nat.succ_pos ℓ₀)
  have hpk : p ≤ k := Nat.le_mul_of_pos_right p (Nat.succ_pos ℓ₀)
  have hkp : k - p = p * ℓ₀ := by simp [k, Nat.mul_add]
  have hm_pref : List.infPrefix u n <+: η.iterWord a k := by
    have h1 := hu'.infPrefix_iterWord_mul (ℓ₀ + 1)
    rw [hu0] at h1
    rw [← h1]
    exact List.infPrefix_prefix_of_le hℓ_lt.le
  obtain ⟨seq, hseq_adm, hseq_eq⟩ := exists_isLetterAdmissibleSeq_prefix_iterWord η hk_pos a
    hm_pref (by simpa [List.length_infPrefix] using hℓ_lt)
  have hne : ∃ i : Fin k, k - p ≤ i.1 ∧ (seq i).1 ≠ [] := by
    by_contra! hall_nil
    let seqTop : Fin p → List A × A := fun j ↦ seq ⟨(k - p) + j.1, by omega⟩
    have htop_adm : η.IsLetterAdmissibleSeq a seqTop :=
      isLetterAdmissibleSeq_slice_top hpk hseq_adm
    have ha_eq : (seq ⟨k - p, by omega⟩).2 = a :=
      first_letter_eq_of_prefix_pow hp hpref1 htop_adm fun j ↦
        hall_nil ⟨(k - p) + j.1, by omega⟩ (by simp)
    have hsum_n : n = η.admissibleLengthSum seq := by
      have := congrArg List.length hseq_eq
      simpa [length_admissibleWord] using this.symm
    cases hk0 : k - p with
    | zero =>
      have hseq_bot : ∀ i : Fin k, (seq i).1 = [] := fun i ↦ hall_nil i (by omega)
      have hn0 : n = 0 := by
        rw [hsum_n, admissibleLengthSum_def]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hseq_bot i, expand_nil, List.length_nil]
      omega
    | succ m =>
      have hkp_lt : k - p < k := by omega
      have hkp_pos : 0 < k - p := by omega
      let seqBot : Fin (k - p) → List A × A := fun j ↦ seq ⟨j.1, by omega⟩
      have hbot_adm : η.IsLetterAdmissibleSeq a seqBot := by
        have h1 := isLetterAdmissibleSeq_slice_bot hkp_lt hseq_adm
        simpa [ha_eq] using h1
      have hsum_top : η.admissibleWord seqTop = [] := by
        rw [List.eq_nil_iff_length_eq_zero, length_admissibleWord, admissibleLengthSum_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hall_nil ⟨(k - p) + j.1, by omega⟩ (by simp), expand_nil, List.length_nil]
      have hsum_eq_bot : η.admissibleLengthSum seq = η.admissibleLengthSum seqBot := by
        rw [← length_admissibleWord, admissibleWord_split_sub hpk seq, List.length_append]
        change ((η.pow (k - p)).expand (η.admissibleWord seqTop)).length +
            (η.admissibleWord seqBot).length = η.admissibleLengthSum seqBot
        rw [hsum_top, expand_nil, List.length_nil, zero_add, length_admissibleWord]
      have hlt_bot := η.admissibleLengthSum_lt_iterWord hkp_pos hbot_adm
      rw [← hsum_eq_bot, ← hsum_n, hkp] at hlt_bot
      omega
  refine ⟨⟨k, seq⟩, ⟨⟨ℓ₀ + 1, rfl⟩, hk_pos, hseq_adm, hne, hseq_eq.symm⟩, ?_⟩
  rintro ⟨k', seq'⟩ ⟨hp_dvd', hk'_pos, hseq'_adm, hne', hseq'_eq⟩
  dsimp only at hp_dvd' hk'_pos hseq'_adm hne' hseq'_eq
  obtain ⟨hlo', hhi'⟩ :=
    rightPeriod_block_bounds hu' hu0 hp_dvd' hk'_pos hseq'_adm hne' hseq'_eq
  rcases hp_dvd' with ⟨ℓ', hℓ'⟩
  have hℓ'_pos : 0 < ℓ' := Nat.pos_of_mul_pos_left (hℓ' ▸ hk'_pos)
  have hkp' : k' - p = p * (ℓ' - 1) := by
    rw [hℓ']
    conv_lhs => rw [show ℓ' = (ℓ' - 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  rw [hkp'] at hlo'
  rw [hℓ'] at hhi'
  have hℓ'_eq : ℓ' = ℓ₀ + 1 := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hlt
    · have hle_k : ℓ' ≤ ℓ₀ := by omega
      have := hmono.monotone hle_k
      omega
    · have hle_k : ℓ₀ + 1 ≤ ℓ' - 1 := by omega
      have := hmono.monotone hle_k
      omega
  have hk_eq : k' = k := hℓ'.trans (congrArg (p * ·) hℓ'_eq)
  subst hk_eq
  have hsum_eq : η.admissibleLengthSum seq' = η.admissibleLengthSum seq := by
    have h1 := congrArg List.length hseq'_eq
    have h2 := congrArg List.length hseq_eq
    simp only [length_admissibleWord] at h1 h2
    omega
  have hseq_final : seq' = seq := η.eq_of_isLetterAdmissibleSeq_sum_eq hseq'_adm hseq_adm hsum_eq
  subst hseq_final
  rfl

/-- Block length bounds `-|η^k(b)| ≤ n < -|η^{k-p}(b)|` for a valid left-periodic admissible
decomposition with `p ∣ k` and non-maximal top `p`-block. -/
theorem leftPeriod_block_bounds {η : WordMorphism A}
    {b : A} {v : { i : ℤ // i < 0 } → A} {p : ℕ} (hv : IsLeftPeriod η v p)
    (hv1 : v ⟨-1, by omega⟩ = b) {k : ℕ}
    {seq : Fin k → List A × A} (hseq : η.IsLetterAdmissibleSeq b seq)
    (hpk : 0 < p ∧ p ≤ k)
    (hcond : η.admissibleWord (fun j : Fin p ↦ seq ⟨k - p + j.1, by omega⟩) ++
        [(seq ⟨k - p, by omega⟩).2] ≠ η.iterWord b p)
    {n : ℤ} (hle : -((η.iterWord b k).length : ℤ) ≤ n) (hn : n ≤ -2)
    (heq : (leftSlice v (η.iterWord b k).length).take ((η.iterWord b k).length - (-n).toNat) =
      η.admissibleWord seq) :
    -((η.iterWord b k).length : ℤ) ≤ n ∧ n < -((η.iterWord b (k - p)).length : ℤ) := by
  refine ⟨hle, ?_⟩
  obtain ⟨hp, hη, heq_v⟩ := (isLeftPeriod_def η v p).mp hv
  have hv' : IsLeftPeriod η v p := (isLeftPeriod_def η v p).mpr ⟨hp, hη, heq_v⟩
  have hsuf : [b] <:+ (η.pow p).mapLetter b := hv1 ▸ hv'.suffix_pow
  let seqTop : Fin p → List A × A := fun j ↦ seq ⟨(k - p) + j.1, by omega⟩
  have htop_adm : η.IsLetterAdmissibleSeq b seqTop :=
    isLetterAdmissibleSeq_slice_top hpk.2 hseq
  have hpref_p : η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2] <+: η.iterWord b p :=
    η.admissibleWord_prefix_iterWord hp htop_adm
  have hpref_ne : η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2] ≠ η.iterWord b p := by
    simpa [seqTop, Nat.add_comm] using hcond
  rcases hpref_p with ⟨t, ht⟩
  have ht_ne : t ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at ht
    exact hpref_ne ht
  have hbsuf : [b] <:+ η.iterWord b p := by
    rwa [iterWord_eq_mapLetter_pow]
  have hb_suf_t : [b] <:+ t := by
    rcases hbsuf with ⟨s, hs⟩
    have hlast : t.getLast ht_ne = b := by
      have hrev := congrArg List.reverse (ht.trans hs.symm)
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at hrev
      rw [← List.dropLast_append_getLast ht_ne, List.reverse_append,
        List.reverse_singleton] at hrev
      exact (by simpa using hrev :
        t.getLast ht_ne = b ∧
          t.dropLast.reverse ++ (seqTop ⟨0, hp⟩).2 :: (η.admissibleWord seqTop).reverse =
            s.reverse).1
    rw [← List.dropLast_append_getLast ht_ne, hlast]
    exact ⟨t.dropLast, rfl⟩
  have hlen_t : (η.iterWord b (k - p)).length ≤ ((η.pow (k - p)).expand t).length := by
    rw [iterWord_def]
    rcases hb_suf_t with ⟨s, hs⟩
    rw [← hs, expand_append, List.length_append]
    exact Nat.le_add_left _ _
  have hlen_iter : (η.iterWord b k).length =
      ((η.pow (k - p)).expand (η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2])).length +
        ((η.pow (k - p)).expand t).length := by
    have hk_eq : k = (k - p) + p := by omega
    conv_lhs => rw [iterWord_def, hk_eq, WordMorphism.pow_add, expand_comp, ← iterWord_def, ← ht,
      expand_append, List.length_append]
  have hn_nat : (-n).toNat ≤ (η.iterWord b k).length := by omega
  have hm_len : η.admissibleLengthSum seq = (η.iterWord b k).length - (-n).toNat := by
    have h1 := congrArg List.length heq
    rw [List.length_take, length_leftSlice, Nat.min_eq_left (by omega), length_admissibleWord] at h1
    exact h1.symm
  have hm_lt : η.admissibleLengthSum seq <
      ((η.pow (k - p)).expand (η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2])).length := by
    have hsplit : η.admissibleLengthSum seq =
        ((η.pow (k - p)).expand (η.admissibleWord seqTop)).length +
          (η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨j.1, by omega⟩)).length := by
      rw [← length_admissibleWord, admissibleWord_split_sub hpk.2 seq, List.length_append]
    have hbot_lt : (η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨j.1, by omega⟩)).length <
        (η.iterWord (seqTop ⟨0, hp⟩).2 (k - p)).length := by
      by_cases hkp0 : k - p = 0
      · have hzero : (η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨j.1, by omega⟩)).length = 0 := by
          rw [length_admissibleWord, admissibleLengthSum_def]
          exact Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
        rw [hzero, hkp0, iterWord_zero, List.length_singleton]
        exact Nat.zero_lt_one
      · have hkp_pos : 0 < k - p := Nat.pos_of_ne_zero hkp0
        have hkp_lt : k - p < k := by omega
        let seqBot : Fin (k - p) → List A × A := fun j ↦ seq ⟨j.1, by omega⟩
        have hbot_adm : η.IsLetterAdmissibleSeq (seqTop ⟨0, hp⟩).2 seqBot := by
          simpa [seqTop, seqBot] using isLetterAdmissibleSeq_slice_bot hkp_lt hseq
        have hlt_b := η.admissibleLengthSum_lt_iterWord hkp_pos hbot_adm
        rwa [← length_admissibleWord] at hlt_b
    rw [hsplit, expand_append, expand_singleton, List.length_append, ← iterWord_eq_mapLetter_pow]
    exact Nat.add_lt_add_left hbot_lt _
  omega

/-- Generalized Dumont–Thomas numeration theorem for a left-infinite periodic point `v` of
period `p ≥ 1` with growing seed letter `v (-1) = b`. -/
theorem existsUnique_dumontThomas_left_period {η : WordMorphism A} {b : A}
    (hb : η.IsGrowingLetter b) {v : { i : ℤ // i < 0 } → A} {p : ℕ} (hv : IsLeftPeriod η v p)
    (hv1 : v ⟨-1, by omega⟩ = b) {n : ℤ} (hn : n ≤ -2) :
    ∃! x : Σ k : ℕ, Fin k → List A × A,
      p ∣ x.1 ∧ 0 < x.1 ∧ η.IsLetterAdmissibleSeq b x.2 ∧
        (∃ hpk : 0 < p ∧ p ≤ x.1,
          η.admissibleWord (fun j : Fin p ↦ x.2 ⟨x.1 - p + j.1, by omega⟩) ++
            [(x.2 ⟨x.1 - p, by omega⟩).2] ≠ η.iterWord b p) ∧
        (∃ _ : -((η.iterWord b x.1).length : ℤ) ≤ n,
          (leftSlice v (η.iterWord b x.1).length).take
            ((η.iterWord b x.1).length - (-n).toNat) = η.admissibleWord x.2) := by
  obtain ⟨hp, hη, heq⟩ := (isLeftPeriod_def η v p).mp hv
  have hv' : IsLeftPeriod η v p := (isLeftPeriod_def η v p).mpr ⟨hp, hη, heq⟩
  have hsuf : [b] <:+ (η.pow p).mapLetter b := hv1 ▸ hv'.suffix_pow
  have hmono : StrictMono (fun ℓ ↦ (η.iterWord b (p * ℓ)).length) :=
    hη.strictMono_length_iterWord_pow_of_suffix hb hp hsuf
  have hN : 2 ≤ (-n).toNat := by omega
  have hex : ∃ ℓ₀ : ℕ, (η.iterWord b (p * ℓ₀)).length < (-n).toNat ∧
      (-n).toNat ≤ (η.iterWord b (p * (ℓ₀ + 1))).length := by
    obtain ⟨K, hK⟩ := (isGrowingLetter_iff.mp hb) (-n).toNat
    have hK_le : (η.iterWord b K).length ≤ (η.iterWord b (p * K)).length :=
      hη.length_iterWord_mono b (Nat.le_mul_of_pos_left K hp)
    let S := (Finset.range (K + 1)).filter fun ℓ ↦ (η.iterWord b (p * ℓ)).length < (-n).toNat
    have h0S : 0 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos K), by simp; omega⟩
    set ℓ₀ := S.max' ⟨0, h0S⟩
    have hℓmem := Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0S⟩)
    have hℓ_lt_K : ℓ₀ < K :=
      hmono.lt_iff_lt.mp ((hℓmem.2.trans hK).trans_le hK_le)
    refine ⟨ℓ₀, hℓmem.2, ?_⟩
    by_contra! hlt
    have hmem : ℓ₀ + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hlt⟩
    have := Finset.le_max' S (ℓ₀ + 1) hmem
    omega
  obtain ⟨ℓ₀, hℓ_lt, hℓ_le⟩ := hex
  let k := p * (ℓ₀ + 1)
  have hk_pos : 0 < k := Nat.mul_pos hp (Nat.succ_pos ℓ₀)
  have hpk : p ≤ k := Nat.le_mul_of_pos_right p (Nat.succ_pos ℓ₀)
  have hkp : k - p = p * ℓ₀ := by simp [k, Nat.mul_add]
  have hslice_eq : leftSlice v (η.iterWord b k).length = η.iterWord b k := by
    have h1 := hv'.leftSlice_iterWord_mul (ℓ₀ + 1)
    rwa [hv1] at h1
  let m := (leftSlice v (η.iterWord b k).length).take ((η.iterWord b k).length - (-n).toNat)
  have hm_pref : m <+: η.iterWord b k := by
    dsimp only [m]
    rw [hslice_eq]
    exact List.take_prefix _ _
  have hm_len : m.length = (η.iterWord b k).length - (-n).toNat := by
    dsimp only [m]
    rw [List.length_take, hslice_eq, Nat.min_eq_left (by omega)]
  have hm_lt : m.length < (η.iterWord b k).length := by
    have hk_le : (-n).toNat ≤ (η.iterWord b k).length := hℓ_le
    have hk_lt : (η.iterWord b (k - p)).length < (-n).toNat := hkp ▸ hℓ_lt
    have hk_pos_len : 0 < (-n).toNat := by omega
    rw [hm_len]
    omega
  obtain ⟨seq, hseq_adm, hseq_eq⟩ :=
    exists_isLetterAdmissibleSeq_prefix_iterWord η hk_pos b hm_pref hm_lt
  have hcond : η.admissibleWord (fun j : Fin p ↦ seq ⟨k - p + j.1, by omega⟩) ++
      [(seq ⟨k - p, by omega⟩).2] ≠ η.iterWord b p := by
    intro heq_top
    let seqTop : Fin p → List A × A := fun j ↦ seq ⟨k - p + j.1, by omega⟩
    have htop_eq : η.admissibleWord seqTop ++ [(seqTop ⟨0, hp⟩).2] = η.iterWord b p := by
      simpa [seqTop] using heq_top
    have ha_eq : (seq ⟨k - p, by omega⟩).2 = b := by
      rcases hsuf with ⟨s, hs⟩
      have hrev := congrArg List.reverse
        ((htop_eq.trans (iterWord_eq_mapLetter_pow η b p)).trans hs.symm)
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton,
        List.reverse_singleton] at hrev
      have he : (seqTop ⟨0, hp⟩).2 = b :=
        (by simpa using hrev : (seqTop ⟨0, hp⟩).2 = b ∧ η.admissibleWord seqTop = s).1
      simpa [seqTop] using he
    have hlen_k : (η.iterWord b k).length =
        ((η.pow (k - p)).expand (η.admissibleWord seqTop)).length +
          (η.iterWord b (k - p)).length := by
      have hk_split : k = (k - p) + p := by omega
      have hsub : (seqTop ⟨0, hp⟩).2 = b := by simpa [seqTop] using ha_eq
      conv_lhs => rw [iterWord_def, hk_split, WordMorphism.pow_add, expand_comp, ← iterWord_def,
        ← htop_eq, expand_append, expand_singleton, List.length_append, ← iterWord_eq_mapLetter_pow,
        hsub]
    have hm_ge : (η.iterWord b k).length - (η.iterWord b (k - p)).length ≤ m.length := by
      rw [← hseq_eq, admissibleWord_split_sub hpk seq, List.length_append, hlen_k]
      change ((η.pow (k - p)).expand (η.admissibleWord seqTop)).length +
          (η.iterWord b (k - p)).length - (η.iterWord b (k - p)).length ≤
        ((η.pow (k - p)).expand (η.admissibleWord seqTop)).length +
          (η.admissibleWord (fun j : Fin (k - p) ↦ seq ⟨j.1, by omega⟩)).length
      omega
    have hk_le : (-n).toNat ≤ (η.iterWord b k).length := hℓ_le
    have hk_lt : (η.iterWord b (k - p)).length < (-n).toNat := hkp ▸ hℓ_lt
    rw [hm_len] at hm_ge
    omega
  refine ⟨⟨k, seq⟩, ⟨⟨ℓ₀ + 1, rfl⟩, hk_pos, hseq_adm, ⟨⟨hp, hpk⟩, hcond⟩, ⟨?_, hseq_eq.symm⟩⟩, ?_⟩
  · have hk_le : (-n).toNat ≤ (η.iterWord b k).length := hℓ_le
    dsimp only
    omega
  rintro ⟨k', seq'⟩ ⟨hp_dvd', hk'_pos, hseq'_adm, ⟨hpk', hcond'⟩, ⟨hle', hseq'_eq⟩⟩
  dsimp only at hp_dvd' hk'_pos hseq'_adm hpk' hcond' hle' hseq'_eq
  obtain ⟨hlo', hhi'⟩ :=
    leftPeriod_block_bounds hv' hv1 hseq'_adm hpk' hcond' hle' hn hseq'_eq
  rcases hp_dvd' with ⟨ℓ', hℓ'⟩
  have hℓ'_pos : 0 < ℓ' := Nat.pos_of_mul_pos_left (hℓ' ▸ hk'_pos)
  have hkp' : k' - p = p * (ℓ' - 1) := by
    rw [hℓ']
    conv_lhs => rw [show ℓ' = (ℓ' - 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  rw [hkp'] at hhi'
  rw [hℓ'] at hlo'
  have hℓ'_eq : ℓ' = ℓ₀ + 1 := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hlt
    · have hle_k : ℓ' ≤ ℓ₀ := by omega
      have := hmono.monotone hle_k
      omega
    · have hle_k : ℓ₀ + 1 ≤ ℓ' - 1 := by omega
      have := hmono.monotone hle_k
      omega
  have hk_eq : k' = k := hℓ'.trans (congrArg (p * ·) hℓ'_eq)
  subst hk_eq
  have hsum_eq : η.admissibleLengthSum seq' = η.admissibleLengthSum seq := by
    have h1 := congrArg List.length hseq'_eq
    have h2 := congrArg List.length hseq_eq
    rw [length_admissibleWord] at h1 h2
    rw [← h1, ← h2]
  have hseq_final : seq' = seq := η.eq_of_isLetterAdmissibleSeq_sum_eq hseq'_adm hseq_adm hsum_eq
  subst hseq_final
  rfl

end PeriodicDumontThomas

end Papers.arxiv_2302_14481

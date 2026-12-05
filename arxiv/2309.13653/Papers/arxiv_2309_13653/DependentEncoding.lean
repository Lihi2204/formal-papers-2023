module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Probabilistic Bounds
   for Data Storage with Feature Selection and Undersampling", arXiv:2309.13653 (v1),
   https://arxiv.org/abs/2309.13653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13653.TypicalSets

/-!
# Slepian–Wolf Dependent Encoding Bounds (Theorem 1) and Unit-Alphabet Counterexample

Formalization of the main achievability and converse encoding theorems of Section 2
(`\label{sec_dep_code}`) of Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».Defs` and
`Papers.«arxiv-2309.13653».TypicalSets`.

## Main declarations

- `Papers.«arxiv-2309.13653».heavySliceSetY_subset_typicalSetY`,
  `Papers.«arxiv-2309.13653».card_heavySliceSetY_le`,
  `Papers.«arxiv-2309.13653».heavySliceSetY_prob_le`,
  `Papers.«arxiv-2309.13653».typicalSetY_diff_heavySliceSetY_prob_ge`,
  `Papers.«arxiv-2309.13653».exists_dependentEncoder_errorProb_le`:
  heavy-slice set $B_Y$, probability bound
  $\mathbb{P}(E_Y \setminus B_Y) \ge 1 - \epsilon - 2^{-2n\epsilon}$,
  and fixed-$n$ encoder existence (`[Nontrivial X]`) with error probability at most
  $3\epsilon + 2^{-2n\epsilon}$.
- `Papers.«arxiv-2309.13653».highCondSliceSetY_subset_typicalSetY`,
  `Papers.«arxiv-2309.13653».typicalSetXY_inter_typicalSetY_prob_le_highCondSliceSetY`,
  `Papers.«arxiv-2309.13653».highCondSliceSetY_prob_ge`,
  `Papers.«arxiv-2309.13653».condTupleProb_le_of_mem_typical`,
  `Papers.«arxiv-2309.13653».le_card_typicalSlice_of_mem_highCondSliceSetY`,
  `Papers.«arxiv-2309.13653».condTupleSetProb_encode_inter_typicalSlice_le`,
  `Papers.«arxiv-2309.13653».one_sub_three_mul_sub_rpow_le_encodingErrorProb`:
  high-conditional-probability slice set $C_Y$ and fixed-$n$ converse error lower bound
  $1 - 3\epsilon - 2^{-n\epsilon}$.
- `Papers.«arxiv-2309.13653».eventually_exists_dependentEncoder_errorProb_le`,
  `Papers.«arxiv-2309.13653».eventually_forall_dependentEncoder_errorProb_ge`,
  `Papers.«arxiv-2309.13653».theorem1a_false_unit_alphabet`:
  Theorem 1(a) (`\label{main_thm}`, `\label{err_up}`, with the sharp `[Nontrivial X]` repair),
  Theorem 1(b) (`\label{main_thm}`, `\label{err_low}`), and the `Unit`-alphabet counterexample
  refuting Theorem 1(a) when `|X| = 1`.
-/

public section

namespace Papers.arxiv_2309_13653

open scoped BigOperators ENNReal

section Helpers

variable {α : Type*}

private lemma sum_indicator_const_one [Fintype α] (S : Set α) :
    ∑ x : α, S.indicator (fun _ ↦ (1 : ℝ)) x = (Nat.card S : ℝ) := by
  classical
  have h1 : ∑ x : α, S.indicator (fun _ ↦ (1 : ℝ)) x = ∑ x ∈ S.toFinset, (1 : ℝ) := by
    rw [← Finset.sum_indicator_subset _ (Finset.subset_univ S.toFinset)]
    exact Finset.sum_congr rfl (fun x _ ↦ by simp [Set.indicator_apply])
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card, Nat.card_eq_fintype_card]

private lemma card_mul_le_sum_indicator [Fintype α] (S : Set α) (f : α → ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, c ≤ f x) :
    (Nat.card S : ℝ) * c ≤ ∑ x : α, S.indicator f x := by
  rw [← sum_indicator_const_one S, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases hx : x ∈ S
  · simpa [hx] using hc x hx
  · simp [hx]

private lemma sum_indicator_le_card_mul [Fintype α] (S : Set α) (f : α → ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, f x ≤ c) :
    ∑ x : α, S.indicator f x ≤ (Nat.card S : ℝ) * c := by
  rw [← sum_indicator_const_one S, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases hx : x ∈ S
  · simpa [hx] using hc x hx
  · simp [hx]

private lemma mul_rpow_neg_cancel (a : ℝ) : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
  rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]

end Helpers


/-! ### Part (a) heavy-slice estimates and fixed-$n$ encoder existence -/

section Achievability

variable {X Y : Type*}

/-- Every heavy-slice side-information vector in $B_Y$ belongs to $E_Y$. -/
theorem heavySliceSetY_subset_typicalSetY (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) :
    heavySliceSetY p H_XY H_Y ε n ⊆ typicalSetY p H_Y ε n := by
  intro y hy
  rw [heavySliceSetY_def] at hy
  exact hy.1

private lemma sum_card_typicalSlice_eq_card_typicalSetXY [Finite X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) :
    ∑ y : Fin n → Y, (Nat.card (typicalSlice p H_XY ε n y) : ℝ) =
      (Nat.card (typicalSetXY p H_XY ε n) : ℝ) := by
  cases nonempty_fintype X
  simp_rw [← sum_indicator_const_one]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun x _ ↦ ?_))
  by_cases hx : (x, y) ∈ typicalSetXY p H_XY ε n
  · have hxs : x ∈ typicalSlice p H_XY ε n y := (mem_typicalSlice_iff p H_XY ε n x y).mpr hx
    rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx]
  · have hxs : x ∉ typicalSlice p H_XY ε n y := by
      rwa [mem_typicalSlice_iff]
    rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]

/-- Upper bound on the cardinality of $B_Y$:
$\# B_Y \le 2^{n(H_Y - 3\epsilon)}$ for $\epsilon \ge 0$. -/
theorem card_heavySliceSetY_le [Finite X] [Finite Y]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    (Nat.card (heavySliceSetY p H_XY H_Y ε n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_Y - 3 * ε)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have h1 :
      (Nat.card (heavySliceSetY p H_XY H_Y ε n) : ℝ) *
        (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY + ε)) := by
    calc
      (Nat.card (heavySliceSetY p H_XY H_Y ε n) : ℝ) *
        (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε))
        ≤ ∑ y : Fin n → Y,
            (heavySliceSetY p H_XY H_Y ε n).indicator
              (fun y ↦ (Nat.card (typicalSlice p H_XY ε n y) : ℝ)) y :=
          card_mul_le_sum_indicator (heavySliceSetY p H_XY H_Y ε n)
            (fun y ↦ (Nat.card (typicalSlice p H_XY ε n y) : ℝ))
            ((2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)))
            (fun y hy ↦ (heavySliceSetY_def p H_XY H_Y ε n ▸ hy).2)
      _ ≤ ∑ y : Fin n → Y, (Nat.card (typicalSlice p H_XY ε n y) : ℝ) :=
          Finset.sum_le_sum (fun y _ ↦ Set.indicator_le_self' (fun _ _ ↦ Nat.cast_nonneg _) y)
      _ = (Nat.card (typicalSetXY p H_XY ε n) : ℝ) :=
          sum_card_typicalSlice_eq_card_typicalSetXY p H_XY ε n
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY + ε)) := card_typicalSetXY_le p H_XY ε n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y + 5 * ε)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel :
      (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) *
        (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y + 5 * ε)) = 1 := by
    rw [mul_comm]
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_XY - H_Y + 5 * ε))
  rw [mul_assoc, hcancel, mul_one, ← Real.rpow_add zero_lt_two] at hmul
  refine le_trans hmul ((Real.rpow_le_rpow_left_iff one_lt_two).mpr ?_)
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Probability upper bound $\mathbb{P}(V \in B_Y) \le 2^{-2n\epsilon}$ for the heavy-slice set
$B_Y$. -/
theorem heavySliceSetY_prob_le [Finite X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    secondTupleSetProb p n (heavySliceSetY p H_XY H_Y ε n) ≤
      (2 : ℝ) ^ (-(2 * (n : ℝ) * ε)) := by
  rw [secondTupleSetProb_def]
  calc
    ∑ v : Fin n → Y, (heavySliceSetY p H_XY H_Y ε n).indicator (secondTupleProb p n) v
      ≤ (Nat.card (heavySliceSetY p H_XY H_Y ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε)) :=
        sum_indicator_le_card_mul (heavySliceSetY p H_XY H_Y ε n) (secondTupleProb p n)
          ((2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε))) (fun y hy ↦ by
            rw [heavySliceSetY_def, Set.mem_ofPred_eq, typicalSetY_def] at hy
            exact hy.1.2)
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (H_Y - 3 * ε)) * (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε)) :=
        mul_le_mul_of_nonneg_right (card_heavySliceSetY_le p H_XY H_Y hε n)
          (le_of_lt (Real.rpow_pos_of_pos zero_lt_two _))
    _ = (2 : ℝ) ^ (-(2 * (n : ℝ) * ε)) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring

/-- Lower bound $\mathbb{P}(V \in E_Y \setminus B_Y) \ge 1 - \epsilon - 2^{-2n\epsilon}$ whenever
$\mathbb{P}(V \in E_Y) \ge 1 - \epsilon$. -/
theorem typicalSetY_diff_heavySliceSetY_prob_ge [Finite X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ}
    (hε : 0 ≤ ε) (hY : 1 - ε ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n)) :
    1 - ε - (2 : ℝ) ^ (-(2 * (n : ℝ) * ε)) ≤
      secondTupleSetProb p n (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n) := by
  have hB := heavySliceSetY_prob_le p H_XY H_Y hε n
  have hsplit :
      secondTupleSetProb p n (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n) +
        secondTupleSetProb p n (heavySliceSetY p H_XY H_Y ε n) =
      secondTupleSetProb p n (typicalSetY p H_Y ε n) := by
    rw [secondTupleSetProb_def, secondTupleSetProb_def, secondTupleSetProb_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    by_cases hvB : v ∈ heavySliceSetY p H_XY H_Y ε n
    · have hvE : v ∈ typicalSetY p H_Y ε n := heavySliceSetY_subset_typicalSetY p H_XY H_Y ε n hvB
      simp [hvB, hvE]
    · by_cases hvE : v ∈ typicalSetY p H_Y ε n <;> simp [hvB, hvE]
  linarith

private lemma exists_injOn_superset_of_card_le {α β : Type*} [Finite α]
    (g₀ : β → α) (hg₀ : Function.Injective g₀) (C : Finset β) (A : Set α)
    (hAC : Nat.card A ≤ C.card) :
    ∃ e : β → α, Set.InjOn e (C : Set β) ∧ A ⊆ e '' (C : Set β) := by
  classical
  cases nonempty_fintype α
  have hC_le : C.card ≤ Fintype.card α := by
    calc
      C.card = (C.image g₀).card := (Finset.card_image_of_injective C hg₀).symm
      _ ≤ (Finset.univ : Finset α).card := Finset.card_le_univ _
      _ = Fintype.card α := Finset.card_univ
  let A' : Finset α := A.toFinset
  have hA'_card : A'.card ≤ C.card := by
    simpa [A', Set.toFinset_card, ← Nat.card_eq_fintype_card] using hAC
  have hdiff_le : C.card - A'.card ≤ (Finset.univ \ A').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ]; omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdiff_le
  have hdisj : Disjoint A' D := Disjoint.mono_right hD_sub disjoint_sdiff_self_right
  let T : Finset α := A' ∪ D
  have hT_card : C.card = T.card := by rw [Finset.card_union_of_disjoint hdisj, hD_card]; omega
  obtain ⟨φ⟩ : Nonempty (C ≃ T) := Fintype.card_eq.mp (by simp [hT_card])
  let e : β → α := fun b ↦ if hb : b ∈ C then (φ ⟨b, hb⟩).1 else g₀ b
  refine ⟨e, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ C := hb₁
    have hb₂' : b₂ ∈ C := hb₂
    simp only [e, hb₁', hb₂', ↓reduceDIte] at heq
    exact congr_arg Subtype.val (φ.injective (Subtype.ext heq))
  · intro a ha
    have haT : a ∈ T := Finset.mem_union_left D (Set.mem_toFinset.mpr ha)
    obtain ⟨⟨b, hb⟩, hφb⟩ := φ.surjective ⟨a, haT⟩
    refine ⟨b, hb, ?_⟩
    simp only [e, hb, ↓reduceDIte]
    exact congr_arg Subtype.val hφb

/-- Fixed-$n$ encoder existence lemma: if $X$ is nontrivial,
$\#\mathcal{C} \ge 2^{n(H_{XY} - H_Y + 5\epsilon)}$,
$\mathbb{P}((U, V) \in E_{XY}) \ge 1 - \epsilon$, and $\mathbb{P}(V \in E_Y) \ge 1 - \epsilon$,
then there exists a $Y$-dependent encoder $f_0$ on $\mathcal{C}$ with error probability at most
$3\epsilon + 2^{-2n\epsilon}$. -/
theorem exists_dependentEncoder_errorProb_le [Fintype X] [Fintype Y] [Nontrivial X]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ} {C : Finset (Fin n → Bool)}
    (hε : 0 ≤ ε)
    (hC : (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤ (C.card : ℝ))
    (hXY : 1 - ε ≤ jointTupleSetProb p n (typicalSetXY p H_XY ε n))
    (hY : 1 - ε ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n)) :
    ∃ f₀ : DependentEncoder X Y n C,
      encodingErrorProb p f₀ ≤ 3 * ε + (2 : ℝ) ^ (-(2 * (n : ℝ) * ε)) := by
  classical
  obtain ⟨x₀, x₁, hx₀₁⟩ := exists_pair_ne X
  let ι : Bool → X := fun b ↦ if b then x₀ else x₁
  have hι : Function.Injective ι := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂
    · rfl
    · exact absurd h.symm hx₀₁
    · exact absurd h hx₀₁
    · rfl
  let g₀ : (Fin n → Bool) → (Fin n → X) := fun c i ↦ ι (c i)
  have hg₀ : Function.Injective g₀ := fun c₁ c₂ h ↦ funext (fun i ↦ hι (congr_fun h i))
  have hex : ∀ y : Fin n → Y,
      ∃ e : (Fin n → Bool) → (Fin n → X),
        Set.InjOn e (C : Set (Fin n → Bool)) ∧
          (y ∈ typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n →
            typicalSlice p H_XY ε n y ⊆ e '' (C : Set (Fin n → Bool))) := by
    intro y
    by_cases hy : y ∈ typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n
    · have hlt : (Nat.card (typicalSlice p H_XY ε n y) : ℝ) <
          (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) := by
        by_contra hge; push Not at hge
        exact hy.2 ((heavySliceSetY_def p H_XY H_Y ε n).symm ▸ ⟨hy.1, hge⟩)
      have hcard_le : Nat.card (typicalSlice p H_XY ε n y) ≤ C.card := by
        exact_mod_cast le_of_lt (lt_of_lt_of_le hlt hC)
      obtain ⟨e, he_inj, he_sub⟩ :=
        exists_injOn_superset_of_card_le g₀ hg₀ C (typicalSlice p H_XY ε n y) hcard_le
      exact ⟨e, he_inj, fun _ ↦ he_sub⟩
    · exact ⟨g₀, hg₀.injOn, fun h ↦ absurd h hy⟩
  choose encode hencode_inj hencode_sub using hex
  let f₀ : DependentEncoder X Y n C := ⟨encode, hencode_inj⟩
  refine ⟨f₀, ?_⟩
  have hpt : ∀ (v : Fin n → Y) (u : Fin n → X),
      Set.indicator {u | u ∉ f₀.encode v '' (C : Set (Fin n → Bool))}
        (fun u ↦ jointTupleProb p n u v) u ≤
      (typicalSetXY p H_XY ε n)ᶜ.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v) +
        (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
          (fun _ ↦ jointTupleProb p n u v) v := by
    intro v u
    have hle : Set.indicator {u | u ∉ f₀.encode v '' (C : Set (Fin n → Bool))}
        (fun u ↦ jointTupleProb p n u v) u ≤ jointTupleProb p n u v :=
      Set.indicator_le_self' (fun x _ ↦ jointTupleProb_nonneg p n x v) u
    have hnn1 : 0 ≤ (typicalSetXY p H_XY ε n)ᶜ.indicator
        (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v) :=
      Set.indicator_nonneg (fun uv _ ↦ jointTupleProb_nonneg p n uv.1 uv.2) (u, v)
    have hnn2 : 0 ≤ (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
        (fun _ ↦ jointTupleProb p n u v) v :=
      Set.indicator_nonneg (fun _ _ ↦ jointTupleProb_nonneg p n u v) v
    by_cases hv : v ∈ typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n
    · by_cases hu : (u, v) ∈ typicalSetXY p H_XY ε n
      · have hu_mem : u ∈ f₀.encode v '' (C : Set (Fin n → Bool)) :=
          hencode_sub v hv ((mem_typicalSlice_iff p H_XY ε n u v).mpr hu)
        have hu_not : u ∉ {u | u ∉ f₀.encode v '' (C : Set (Fin n → Bool))} := by
          simpa using hu_mem
        rw [Set.indicator_of_notMem hu_not]
        linarith
      · have hu' : (u, v) ∈ (typicalSetXY p H_XY ε n)ᶜ := hu
        rw [Set.indicator_of_mem hu']
        linarith
    · have hv' : v ∈ (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ := hv
      rw [Set.indicator_of_mem hv']
      linarith
  have hsum_le :
      encodingErrorProb p f₀ ≤
        (1 - jointTupleSetProb p n (typicalSetXY p H_XY ε n)) +
          (1 - secondTupleSetProb p n
            (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)) := by
    have h1 :
        encodingErrorProb p f₀ ≤
          (∑ v : Fin n → Y, ∑ u : Fin n → X,
            (typicalSetXY p H_XY ε n)ᶜ.indicator
              (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v)) +
          (∑ v : Fin n → Y, ∑ u : Fin n → X,
            (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
              (fun _ ↦ jointTupleProb p n u v) v) := by
      rw [encodingErrorProb_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ ↦ ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun u _ ↦ hpt v u)
    have h2 :
        (∑ v : Fin n → Y, ∑ u : Fin n → X,
          (typicalSetXY p H_XY ε n)ᶜ.indicator
            (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v)) =
        1 - jointTupleSetProb p n (typicalSetXY p H_XY ε n) := by
      rw [← Fintype.sum_prod_type_right]
      have hadd :
          (∑ uv : (Fin n → X) × (Fin n → Y),
            (typicalSetXY p H_XY ε n)ᶜ.indicator
              (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv) +
          jointTupleSetProb p n (typicalSetXY p H_XY ε n) = 1 := by
        rw [jointTupleSetProb_def, ← Finset.sum_add_distrib]
        have hc : ∀ uv : (Fin n → X) × (Fin n → Y),
            (typicalSetXY p H_XY ε n)ᶜ.indicator
              (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv +
            (typicalSetXY p H_XY ε n).indicator
              (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv =
            jointTupleProb p n uv.1 uv.2 :=
          fun uv ↦ Set.indicator_compl_add_self_apply _ _ uv
        simp_rw [hc, sum_jointTupleProb_eq_one]
      linarith
    have h3 :
        (∑ v : Fin n → Y, ∑ u : Fin n → X,
          (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
            (fun _ ↦ jointTupleProb p n u v) v) =
        1 - secondTupleSetProb p n
          (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n) := by
      have hinner : ∀ v : Fin n → Y,
          (∑ u : Fin n → X,
            (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
              (fun _ ↦ jointTupleProb p n u v) v) =
          (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)ᶜ.indicator
            (secondTupleProb p n) v := by
        intro v
        by_cases hv : v ∈ typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n <;>
          simp [hv, sum_jointTupleProb_fst_eq_secondTupleProb]
      simp_rw [hinner]
      have hadd := tupleSetProb_compl_add_self (fun i ↦ secondMarginalPMF (p i)) n
        (typicalSetY p H_Y ε n \ heavySliceSetY p H_XY H_Y ε n)
      simp only [← secondTupleSetProb_eq_tupleSetProb, secondTupleSetProb_def] at hadd
      rw [secondTupleSetProb_def]
      linarith
    linarith
  have hdiff := typicalSetY_diff_heavySliceSetY_prob_ge p (H_XY := H_XY) hε hY
  linarith

end Achievability

/-! ### Part (b) conditional probability and converse error bounds -/

section Converse

variable {X Y : Type*}

/-- Every high-conditional-probability side-information vector in $C_Y$ belongs to $E_Y$. -/
theorem highCondSliceSetY_subset_typicalSetY [Fintype X]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y ε : ℝ) (n : ℕ) :
    highCondSliceSetY p H_XY H_Y ε n ⊆ typicalSetY p H_Y ε n := by
  intro y hy
  rw [highCondSliceSetY_def] at hy
  exact hy.1

private lemma condTupleSetProb_mul_secondTupleProb [Fintype X] [Finite Y]
    (p : ℕ → PMF (X × Y)) (n : ℕ) (y : Fin n → Y) (S : Set (Fin n → X)) :
    condTupleSetProb p n y S * secondTupleProb p n y =
      ∑ x : Fin n → X, S.indicator (fun x ↦ jointTupleProb p n x y) x := by
  rw [condTupleSetProb_def]
  by_cases hy : secondTupleProb p n y = 0
  · rw [hy, mul_zero]
    have hsum_zero : ∑ x : Fin n → X, jointTupleProb p n x y = 0 := by
      rw [sum_jointTupleProb_fst_eq_secondTupleProb, hy]
    have hx_zero : ∀ x : Fin n → X, jointTupleProb p n x y = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ jointTupleProb_nonneg p n u y)).mp
        hsum_zero x (Finset.mem_univ x)
    symm
    exact Finset.sum_eq_zero (fun x _ ↦ by simp [hx_zero x])
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx, condTupleProb_def, div_mul_cancel₀ _ hy]

private lemma condTupleSetProb_le_one [Fintype X] [Finite Y]
    (p : ℕ → PMF (X × Y)) (n : ℕ) (y : Fin n → Y) (S : Set (Fin n → X)) :
    condTupleSetProb p n y S ≤ 1 := by
  by_cases hy : secondTupleProb p n y = 0
  · have hzero : condTupleSetProb p n y S = 0 := by
      rw [condTupleSetProb_def]
      exact Finset.sum_eq_zero (fun x _ ↦ by simp [condTupleProb_def, hy])
    linarith
  · have hy_pos : 0 < secondTupleProb p n y :=
      lt_of_le_of_ne (secondTupleProb_nonneg p n y) (Ne.symm hy)
    rw [← mul_le_mul_iff_left₀ hy_pos, condTupleSetProb_mul_secondTupleProb, one_mul,
      ← sum_jointTupleProb_fst_eq_secondTupleProb]
    exact Finset.sum_le_sum (fun x _ ↦
      Set.indicator_le_self' (fun u _ ↦ jointTupleProb_nonneg p n u y) x)

/-- Upper bound
$\mathbb{P}((U, V) \in E_{XY} \wedge V \in E_Y) \le \mathbb{P}(V \in C_Y) + \epsilon$
obtained by conditioning on $V = y \in E_Y$ and splitting across $C_Y$ and $E_Y \setminus C_Y$. -/
theorem typicalSetXY_inter_typicalSetY_prob_le_highCondSliceSetY [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY H_Y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    jointTupleSetProb p n
      {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} ≤
      secondTupleSetProb p n (highCondSliceSetY p H_XY H_Y ε n) + ε := by
  have hdecomp :
      jointTupleSetProb p n
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} =
      ∑ y : Fin n → Y,
        (typicalSetY p H_Y ε n).indicator
          (fun y ↦ condTupleSetProb p n y (typicalSlice p H_XY ε n y) *
            secondTupleProb p n y) y := by
    rw [jointTupleSetProb_def, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    by_cases hy : y ∈ typicalSetY p H_Y ε n
    · rw [Set.indicator_of_mem hy, condTupleSetProb_mul_secondTupleProb]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      by_cases hx : (x, y) ∈ typicalSetXY p H_XY ε n
      · have hxs : x ∈ typicalSlice p H_XY ε n y := (mem_typicalSlice_iff p H_XY ε n x y).mpr hx
        have hx' : (x, y) ∈ {uv : (Fin n → X) × (Fin n → Y) |
            uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} := ⟨hx, hy⟩
        rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx']
      · have hxs : x ∉ typicalSlice p H_XY ε n y := by
          rwa [mem_typicalSlice_iff]
        have hx' : (x, y) ∉ {uv : (Fin n → X) × (Fin n → Y) |
            uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} := fun h ↦ hx h.1
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx']
    · simp [hy]
  rw [hdecomp]
  calc
    ∑ y : Fin n → Y,
      (typicalSetY p H_Y ε n).indicator
        (fun y ↦ condTupleSetProb p n y (typicalSlice p H_XY ε n y) *
          secondTupleProb p n y) y
      ≤ ∑ y : Fin n → Y,
          ((highCondSliceSetY p H_XY H_Y ε n).indicator (secondTupleProb p n) y +
            ε * (typicalSetY p H_Y ε n \ highCondSliceSetY p H_XY H_Y ε n).indicator
              (secondTupleProb p n) y) := by
        refine Finset.sum_le_sum (fun y _ ↦ ?_)
        have hnn := secondTupleProb_nonneg p n y
        by_cases hyC : y ∈ highCondSliceSetY p H_XY H_Y ε n
        · have hyE : y ∈ typicalSetY p H_Y ε n :=
            highCondSliceSetY_subset_typicalSetY p H_XY H_Y ε n hyC
          have hle1 := condTupleSetProb_le_one p n y (typicalSlice p H_XY ε n y)
          simp [hyC, hyE]; nlinarith
        · by_cases hyE : y ∈ typicalSetY p H_Y ε n
          · have hlt : condTupleSetProb p n y (typicalSlice p H_XY ε n y) < ε := by
              by_contra hge; push Not at hge
              exact hyC ((highCondSliceSetY_def p H_XY H_Y ε n).symm ▸ ⟨hyE, hge⟩)
            have hyDiff : y ∈ typicalSetY p H_Y ε n \ highCondSliceSetY p H_XY H_Y ε n :=
              ⟨hyE, hyC⟩
            simp [hyC, hyE, hyDiff]; nlinarith
          · simp [hyC, hyE]
    _ = secondTupleSetProb p n (highCondSliceSetY p H_XY H_Y ε n) +
          ε * secondTupleSetProb p n
            (typicalSetY p H_Y ε n \ highCondSliceSetY p H_XY H_Y ε n) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← secondTupleSetProb_def,
          ← secondTupleSetProb_def]
    _ ≤ secondTupleSetProb p n (highCondSliceSetY p H_XY H_Y ε n) + ε := by
        have h1 : secondTupleSetProb p n
            (typicalSetY p H_Y ε n \ highCondSliceSetY p H_XY H_Y ε n) ≤ 1 := by
          rw [secondTupleSetProb_eq_tupleSetProb]
          exact tupleSetProb_le_one (fun i ↦ secondMarginalPMF (p i)) n
            (typicalSetY p H_Y ε n \ highCondSliceSetY p H_XY H_Y ε n)
        linarith [mul_le_of_le_one_right hε h1]

/-- Lower bound $\mathbb{P}(V \in C_Y) \ge 1 - 3\epsilon$ whenever
$\mathbb{P}((U, V) \in E_{XY} \wedge V \in E_Y) \ge 1 - 2\epsilon$. -/
theorem highCondSliceSetY_prob_ge [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ}
    (hinter : 1 - 2 * ε ≤
      jointTupleSetProb p n
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n}) :
    1 - 3 * ε ≤ secondTupleSetProb p n (highCondSliceSetY p H_XY H_Y ε n) := by
  have hprob_le_one :
      jointTupleSetProb p n
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} ≤ 1 := by
    rw [jointTupleSetProb_def]
    calc
      ∑ uv : (Fin n → X) × (Fin n → Y),
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n}.indicator
          (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv
        ≤ ∑ uv : (Fin n → X) × (Fin n → Y), jointTupleProb p n uv.1 uv.2 :=
          Finset.sum_le_sum (fun uv _ ↦
            Set.indicator_le_self' (fun x _ ↦ jointTupleProb_nonneg p n x.1 x.2) uv)
      _ = 1 := sum_jointTupleProb_eq_one p n
  have hε : 0 ≤ ε := by linarith
  have hup := typicalSetXY_inter_typicalSetY_prob_le_highCondSliceSetY p H_XY H_Y hε n
  linarith

/-- Pointwise conditional probability upper bound
$p_{U \mid V}(x \mid y) \le 2^{-n(H_{XY} - H_Y - 2\epsilon)}$ for $y \in E_Y$ and $x \in A_y$. -/
theorem condTupleProb_le_of_mem_typical
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ}
    {x : Fin n → X} {y : Fin n → Y}
    (hy : y ∈ typicalSetY p H_Y ε n) (hx : x ∈ typicalSlice p H_XY ε n y) :
    condTupleProb p n x y ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) := by
  rw [condTupleProb_def]
  rw [typicalSetY_def] at hy
  rw [mem_typicalSlice_iff, typicalSetXY_def] at hx
  have hlow_y : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) := Real.rpow_pos_of_pos zero_lt_two _
  calc
    jointTupleProb p n x y / secondTupleProb p n y
      ≤ (2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε)) / (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) :=
        div_le_div₀ (le_of_lt (Real.rpow_pos_of_pos zero_lt_two _)) hx.2 hlow_y hy.1
    _ = (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) := by
        rw [← Real.rpow_sub zero_lt_two]; congr 1; ring

/-- Slice cardinality lower bound $\# A_y \ge \epsilon \cdot 2^{n(H_{XY} - H_Y - 2\epsilon)}$ for
every $y \in C_Y$. -/
theorem le_card_typicalSlice_of_mem_highCondSliceSetY [Fintype X]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ} {y : Fin n → Y}
    (hy : y ∈ highCondSliceSetY p H_XY H_Y ε n) :
    ε * (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 2 * ε)) ≤
      (Nat.card (typicalSlice p H_XY ε n y) : ℝ) := by
  rw [highCondSliceSetY_def] at hy
  have hy2 := hy.2
  rw [condTupleSetProb_def] at hy2
  have h1 : ε ≤
      (Nat.card (typicalSlice p H_XY ε n y) : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) :=
    le_trans hy2
      (sum_indicator_le_card_mul (typicalSlice p H_XY ε n y) (fun x ↦ condTupleProb p n x y)
        ((2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)))
        (fun _ hx ↦ condTupleProb_le_of_mem_typical p hy.1 hx))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 2 * ε)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel :
      (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) *
        (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 2 * ε)) = 1 := by
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_XY - H_Y - 2 * ε))
  rwa [mul_assoc, hcancel, mul_one] at hmul

/-- Conditional probability upper bound
$\mathbb{P}_y(f_y(\mathcal{C}) \cap A_y) \le 2^{-n\epsilon}$ for any encoder $f$ on a code
$\mathcal{C}$ of size at most $2^{n(H_{XY} - H_Y - 3\epsilon)}$ and any $y \in E_Y$. -/
theorem condTupleSetProb_encode_inter_typicalSlice_le [Fintype X]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C)
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 3 * ε)))
    {y : Fin n → Y} (hy : y ∈ typicalSetY p H_Y ε n) :
    condTupleSetProb p n y
      ((f.encode y '' (C : Set (Fin n → Bool))) ∩ typicalSlice p H_XY ε n y) ≤
      (2 : ℝ) ^ (-(n : ℝ) * ε) := by
  classical
  let S : Set (Fin n → X) :=
    (f.encode y '' (C : Set (Fin n → Bool))) ∩ typicalSlice p H_XY ε n y
  have hcard_inter : (Nat.card S : ℝ) ≤ (C.card : ℝ) := by
    have hle_nat : Nat.card S ≤ C.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      calc
        S.toFinset.card ≤ (C.image (f.encode y)).card := by
          refine Finset.card_le_card (fun x hx ↦ ?_)
          rw [Set.mem_toFinset] at hx
          exact Finset.mem_image.mpr hx.1
        _ ≤ C.card := Finset.card_image_le
    exact_mod_cast hle_nat
  calc
    condTupleSetProb p n y S
      ≤ (Nat.card S : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) := by
        rw [condTupleSetProb_def]
        exact sum_indicator_le_card_mul S (fun x ↦ condTupleProb p n x y)
          ((2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)))
          (fun _ hx ↦ condTupleProb_le_of_mem_typical p hy hx.2)
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 3 * ε)) *
          (2 : ℝ) ^ (-(n : ℝ) * (H_XY - H_Y - 2 * ε)) :=
        mul_le_mul_of_nonneg_right (le_trans hcard_inter hC)
          (le_of_lt (Real.rpow_pos_of_pos zero_lt_two _))
    _ = (2 : ℝ) ^ (-(n : ℝ) * ε) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring

/-- Fixed-$n$ converse lower bound on encoding error probability: if
$\mathbb{P}((U, V) \in E_{XY} \wedge V \in E_Y) \ge 1 - 2\epsilon$ and
$\#\mathcal{C} \le 2^{n(H_{XY} - H_Y - 3\epsilon)}$, then every encoder $f$ on $\mathcal{C}$
has error probability $q(f, \mathcal{C}) \ge 1 - 3\epsilon - 2^{-n\epsilon}$. -/
theorem one_sub_three_mul_sub_rpow_le_encodingErrorProb [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ} {C : Finset (Fin n → Bool)}
    (hε : 0 ≤ ε)
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 3 * ε)))
    (hinter : 1 - 2 * ε ≤
      jointTupleSetProb p n
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n})
    (f : DependentEncoder X Y n C) :
    1 - 3 * ε - (2 : ℝ) ^ (-(n : ℝ) * ε) ≤ encodingErrorProb p f := by
  let E : Set ((Fin n → X) × (Fin n → Y)) :=
    {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n}
  let I : (Fin n → Y) → Set (Fin n → X) := fun v ↦
    (f.encode v '' (C : Set (Fin n → Bool))) ∩ typicalSlice p H_XY ε n v
  have hpt : ∀ (v : Fin n → Y) (u : Fin n → X),
      Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
        (fun u ↦ jointTupleProb p n u v) u ≤
      Eᶜ.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v) +
        (typicalSetY p H_Y ε n).indicator
          (fun v ↦ (I v).indicator (fun u ↦ jointTupleProb p n u v) u) v := by
    intro v u
    have hle : Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
        (fun u ↦ jointTupleProb p n u v) u ≤ jointTupleProb p n u v :=
      Set.indicator_le_self' (fun x _ ↦ jointTupleProb_nonneg p n x v) u
    by_cases hE : (u, v) ∈ E
    · have hu_slice : u ∈ typicalSlice p H_XY ε n v :=
        (mem_typicalSlice_iff p H_XY ε n u v).mpr hE.1
      have hv_typ : v ∈ typicalSetY p H_Y ε n := hE.2
      by_cases huC : u ∈ f.encode v '' (C : Set (Fin n → Bool))
      · have huI : u ∈ I v := ⟨huC, hu_slice⟩
        simp [hE, hv_typ, huC, huI]
      · have huI : u ∉ I v := fun h ↦ huC h.1
        simp [hE, hv_typ, huC, huI]
    · have hEc : (u, v) ∈ Eᶜ := hE
      rw [Set.indicator_of_mem hEc]
      have hnn2 : 0 ≤ (typicalSetY p H_Y ε n).indicator
          (fun v ↦ (I v).indicator (fun u ↦ jointTupleProb p n u v) u) v :=
        Set.indicator_nonneg (fun v' _ ↦
          Set.indicator_nonneg (fun x _ ↦ jointTupleProb_nonneg p n x v') u) v
      linarith
  have hsucc_le :
      (∑ v : Fin n → Y, ∑ u : Fin n → X,
        Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
          (fun u ↦ jointTupleProb p n u v) u) ≤
      (1 - jointTupleSetProb p n E) + (2 : ℝ) ^ (-(n : ℝ) * ε) := by
    calc
      (∑ v : Fin n → Y, ∑ u : Fin n → X,
        Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
          (fun u ↦ jointTupleProb p n u v) u)
        ≤ (∑ v : Fin n → Y, ∑ u : Fin n → X,
            Eᶜ.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) (u, v)) +
          (∑ v : Fin n → Y, ∑ u : Fin n → X,
            (typicalSetY p H_Y ε n).indicator
              (fun v ↦ (I v).indicator (fun u ↦ jointTupleProb p n u v) u) v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun v _ ↦ ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun u _ ↦ hpt v u)
      _ ≤ (1 - jointTupleSetProb p n E) + (2 : ℝ) ^ (-(n : ℝ) * ε) := by
          gcongr
          · rw [← Fintype.sum_prod_type_right]
            have hadd :
                (∑ uv : (Fin n → X) × (Fin n → Y),
                  Eᶜ.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv) +
                jointTupleSetProb p n E = 1 := by
              rw [jointTupleSetProb_def, ← Finset.sum_add_distrib]
              have hc : ∀ uv : (Fin n → X) × (Fin n → Y),
                  Eᶜ.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv +
                    E.indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv =
                  jointTupleProb p n uv.1 uv.2 :=
                fun uv ↦ Set.indicator_compl_add_self_apply _ _ uv
              simp_rw [hc, sum_jointTupleProb_eq_one]
            linarith
          · calc
              (∑ v : Fin n → Y, ∑ u : Fin n → X,
                (typicalSetY p H_Y ε n).indicator
                  (fun v ↦ (I v).indicator (fun u ↦ jointTupleProb p n u v) u) v)
                ≤ ∑ v : Fin n → Y, secondTupleProb p n v * (2 : ℝ) ^ (-(n : ℝ) * ε) := by
                  refine Finset.sum_le_sum (fun v _ ↦ ?_)
                  by_cases hv : v ∈ typicalSetY p H_Y ε n
                  · simp_rw [Set.indicator_of_mem hv]
                    rw [← condTupleSetProb_mul_secondTupleProb, mul_comm (secondTupleProb p n v)]
                    exact mul_le_mul_of_nonneg_right
                      (condTupleSetProb_encode_inter_typicalSlice_le p f hC hv)
                      (secondTupleProb_nonneg p n v)
                  · simp_rw [Set.indicator_of_notMem hv]
                    rw [Finset.sum_const_zero]
                    exact mul_nonneg (secondTupleProb_nonneg p n v)
                      (le_of_lt (Real.rpow_pos_of_pos zero_lt_two _))
              _ = (2 : ℝ) ^ (-(n : ℝ) * ε) := by
                  rw [← Finset.sum_mul, sum_secondTupleProb_eq_one, one_mul]
  rw [encodingErrorProb_eq_one_sub_indicator]
  linarith

end Converse

/-! ### Asymptotic achievability and converse bounds on encoding error probability -/

section MainTheorem

variable {X Y : Type*}

private lemma eventually_rpow_neg_mul_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (-(n : ℝ) * c) ≤ ε := by
  let N : ℕ := ⌈(-Real.logb 2 ε) / c⌉₊
  refine (Filter.eventually_ge_atTop N).mono (fun n hn ↦ ?_)
  have h1 : (-Real.logb 2 ε) / c ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h2 : -Real.logb 2 ε ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp h1
  have h3 : -(n : ℝ) * c ≤ Real.logb 2 ε := by linarith
  have h4 := (Real.rpow_le_rpow_left_iff one_lt_two).mpr h3
  rwa [Real.rpow_logb zero_lt_two (ne_of_gt one_lt_two) hε] at h4

/-- Achievable-rate upper bound on encoding error probability (Theorem 1(a), `\label{main_thm}`,
`\label{err_up}`, repaired with `[Nontrivial X]`): if `X` is nontrivial and the rate `R > 0`
satisfies `R > H_{XY} - H_Y + 5 * ε` and the binary codes `C n ⊆ {0, 1}^n` have size exceeding
`2^(n * R) - 1`, then for all sufficiently large `n` there exists a `Y`-dependent encoder `f₀` on
`C n` whose error probability satisfies `encodingErrorProb p f₀ ≤ 4 * ε`. -/
theorem eventually_exists_dependentEncoder_errorProb_le
    [Fintype X] [Fintype Y] [Nontrivial X]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_XY H_Y ε R : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hent : HasEntropyLimits p H_XY H_Y)
    (hε : 0 < ε) (hR_pos : 0 < R)
    (hR_gt : H_XY - H_Y + 5 * ε < R)
    (C : ∀ n : ℕ, Finset (Fin n → Bool))
    (hC : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) - 1 < ((C n).card : ℝ)) :
    ∀ᶠ n in Filter.atTop,
      ∃ f₀ : DependentEncoder X Y n (C n), encodingErrorProb p f₀ ≤ 4 * ε := by
  have hδ : 0 < R - (H_XY - H_Y + 5 * ε) := sub_pos.mpr hR_gt
  let N₁ : ℕ := ⌈1 / (R - (H_XY - H_Y + 5 * ε))⌉₊ + 1
  have hN₁ : ∀ᶠ n : ℕ in Filter.atTop, N₁ ≤ n := Filter.eventually_ge_atTop N₁
  have hrpow : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (-(n : ℝ) * (2 * ε)) ≤ ε :=
    eventually_rpow_neg_mul_le (by linarith) hε
  have hXY := eventually_typicalSetXY_prob_ge p hε₁ hprob hent hε
  have hY := eventually_typicalSetY_prob_ge p hε₁ hprob hent hε
  refine (hN₁.and (hrpow.and (hXY.and hY))).mono (fun n ⟨hnN₁, hrpow_n, hXY_n, hY_n⟩ ↦ ?_)
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hnN₁
  have hceil_nat : ⌈1 / (R - (H_XY - H_Y + 5 * ε))⌉₊ ≤ n := (Nat.le_succ _).trans hnN₁
  have h1_le_nδ : 1 ≤ (n : ℝ) * (R - (H_XY - H_Y + 5 * ε)) :=
    (div_le_iff₀ hδ).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_nat))
  have hcard_ge : (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤ ((C n).card : ℝ) := by
    by_cases hA : (n : ℝ) * (H_XY - H_Y + 5 * ε) ≤ 0
    · have h2A : (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) ≤ 1 := by
        simpa using (Real.rpow_le_rpow_left_iff one_lt_two).mpr hA
      have hnR_pos : 0 < (n : ℝ) * R := mul_pos (Nat.cast_pos.mpr hn_pos) hR_pos
      have h2B : 1 < (2 : ℝ) ^ ((n : ℝ) * R) := by
        simpa using (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hnR_pos
      have hcard_pos_real : (0 : ℝ) < ((C n).card : ℝ) := by have := hC n; linarith
      have hcard_pos : 1 ≤ (C n).card := Nat.cast_pos.mp hcard_pos_real
      exact le_trans h2A (by exact_mod_cast hcard_pos)
    · push Not at hA
      have h2A : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) := by
        simpa using (Real.rpow_le_rpow_left_iff one_lt_two).mpr (le_of_lt hA)
      have h2δ : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R - (H_XY - H_Y + 5 * ε))) := by
        simpa using (Real.rpow_le_rpow_left_iff one_lt_two).mpr h1_le_nδ
      have hsplit : (2 : ℝ) ^ ((n : ℝ) * R) =
          (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y + 5 * ε)) *
            (2 : ℝ) ^ ((n : ℝ) * (R - (H_XY - H_Y + 5 * ε))) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have hCn := hC n
      nlinarith
  obtain ⟨f₀, hf₀⟩ :=
    exists_dependentEncoder_errorProb_le p (le_of_lt hε) hcard_ge hXY_n hY_n
  refine ⟨f₀, ?_⟩
  have hrpow_eq : (2 : ℝ) ^ (-(2 * (n : ℝ) * ε)) = (2 : ℝ) ^ (-(n : ℝ) * (2 * ε)) := by
    congr 1; ring
  linarith

/-- Converse lower bound on encoding error probability (Theorem 1(b), `\label{main_thm}`,
`\label{err_low}`): if the rate `R > 0` satisfies `R < H_{XY} - H_Y - 3 * ε` and the binary
codes `C n ⊆ {0, 1}^n` have size at most `2^(n * R) + 1`, then for all sufficiently large `n` every
`Y`-dependent encoder `f` on `C n` has error probability `encodingErrorProb p f ≥ 1 - 4 * ε`. -/
theorem eventually_forall_dependentEncoder_errorProb_ge
    [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_XY H_Y ε R : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hent : HasEntropyLimits p H_XY H_Y)
    (hε : 0 < ε) (hR_pos : 0 < R)
    (hR_lt_ent : R < H_XY - H_Y - 3 * ε)
    (C : ∀ n : ℕ, Finset (Fin n → Bool))
    (hC : ∀ n : ℕ, ((C n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) + 1) :
    ∀ᶠ n in Filter.atTop,
      ∀ f : DependentEncoder X Y n (C n), 1 - 4 * ε ≤ encodingErrorProb p f := by
  have hδ : 0 < (H_XY - H_Y - 3 * ε) - R := sub_pos.mpr hR_lt_ent
  let N₁ : ℕ := ⌈1 / ((H_XY - H_Y - 3 * ε) - R)⌉₊ + 1
  have hN₁ : ∀ᶠ n : ℕ in Filter.atTop, N₁ ≤ n := Filter.eventually_ge_atTop N₁
  have hrpow : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (-(n : ℝ) * ε) ≤ ε :=
    eventually_rpow_neg_mul_le hε hε
  have hinter := eventually_typicalSetXY_inter_typicalSetY_prob_ge p hε₁ hprob hent hε
  refine (hN₁.and (hrpow.and hinter)).mono (fun n ⟨hnN₁, hrpow_n, hinter_n⟩ f ↦ ?_)
  have hceil_nat : ⌈1 / ((H_XY - H_Y - 3 * ε) - R)⌉₊ ≤ n := (Nat.le_succ _).trans hnN₁
  have h1_le_nδ : 1 ≤ (n : ℝ) * ((H_XY - H_Y - 3 * ε) - R) :=
    (div_le_iff₀ hδ).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_nat))
  have hcard_le : ((C n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 3 * ε)) := by
    have hnR_pos : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hR_pos)
    have h2B : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      simpa using (Real.rpow_le_rpow_left_iff one_lt_two).mpr hnR_pos
    have h2δ : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((H_XY - H_Y - 3 * ε) - R)) := by
      simpa using (Real.rpow_le_rpow_left_iff one_lt_two).mpr h1_le_nδ
    have hsplit : (2 : ℝ) ^ ((n : ℝ) * (H_XY - H_Y - 3 * ε)) =
        (2 : ℝ) ^ ((n : ℝ) * R) *
          (2 : ℝ) ^ ((n : ℝ) * ((H_XY - H_Y - 3 * ε) - R)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hCn := hC n
    nlinarith
  have hlow :=
    one_sub_three_mul_sub_rpow_le_encodingErrorProb p (le_of_lt hε) hcard_le hinter_n f
  linarith

private lemma tendsto_cesaro_const (c : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ _i ∈ Finset.range n, c) / (n : ℝ))
      Filter.atTop (nhds c) := by
  refine (tendsto_const_nhds (x := c)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hn_ne]

/-- Counterexample refuting the literal statement of Theorem 1(a) (`\label{main_thm}`,
`\label{err_up}` in `msast_prob_bds_str.tex:204`) when `X` has cardinality `1`: on
`X = Unit, Y = Bool` with uniform marginals (`ε₁ = ε₂ = 1/2 > 0`), `H_XY = H_Y = 1 > 0`,
`ε = 1/16 > 0`, and `0 < R = 1/2 < 1`, all standing and local hypotheses of Theorem 1(a) hold
(`H_XY - H_Y + 5 * ε = 5/16 < 1/2 = R`), yet for every even `n ≥ 2` and every code `C` of size
`2^(n * R) ≥ 2` no `Y`-dependent injective encoder `C → (Fin n → Unit)` can exist. -/
theorem theorem1a_false_unit_alphabet :
    ∃ (p : ℕ → PMF (Unit × Bool)) (ε₁ ε₂ H_XY H_Y ε R : ℝ),
      0 < ε₁ ∧ 0 < ε₂ ∧ 0 < H_XY ∧ 0 < H_Y ∧
      HasUniformProbBounds p ε₁ ε₂ ∧ HasEntropyLimits p H_XY H_Y ∧
      0 < ε ∧ 0 < R ∧ R < 1 ∧ H_XY - H_Y + 5 * ε < R ∧
      ¬ (∀ᶠ n in Filter.atTop, ∀ C : Finset (Fin n → Bool),
          (C.card : ℝ) = (2 : ℝ) ^ ((n : ℝ) * R) →
          ∃ f₀ : DependentEncoder Unit Bool n C, encodingErrorProb p f₀ ≤ 4 * ε) := by
  classical
  let q : PMF (Unit × Bool) := PMF.ofFintype
    (fun _ : Unit × Bool ↦ (1 : ℝ≥0∞) / 2)
    (by rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
        simp [ENNReal.inv_two_add_inv_two])
  have hq_toReal : ∀ x y, (q (x, y)).toReal = 1 / 2 := fun x y ↦ by
    dsimp [q]; simp
  have hm_toReal : ∀ y, (secondMarginalPMF q y).toReal = 1 / 2 := fun y ↦ by
    rw [secondMarginalPMF_toReal, Fintype.sum_unique, hq_toReal default y]
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have h : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h, Real.logb_rpow zero_lt_two (ne_of_gt one_lt_two)]
  have hj_ent : jointEntropyBase2 q = 1 := by
    rw [jointEntropyBase2_eq_sum, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
      hq_toReal default true, hq_toReal default false, hlog_half]
    norm_num
  have hm_ent : secondMarginalEntropyBase2 q = 1 := by
    rw [secondMarginalEntropyBase2_eq_sum, Fintype.sum_bool,
      hm_toReal true, hm_toReal false, hlog_half]
    norm_num
  let p : ℕ → PMF (Unit × Bool) := fun _ ↦ q
  have hprob : HasUniformProbBounds p (1 / 2) (1 / 2) := by
    rw [hasUniformProbBounds_def]
    refine ⟨fun _ x y ↦ ?_, fun _ y ↦ ?_⟩
    · rw [hq_toReal]; exact ⟨le_rfl, le_rfl⟩
    · rw [hm_toReal]; exact ⟨le_rfl, le_rfl⟩
  have hent : HasEntropyLimits p 1 1 := by
    rw [hasEntropyLimits_def]
    refine ⟨?_, ?_⟩
    · simpa [p, hj_ent] using tendsto_cesaro_const 1
    · simpa [p, hm_ent] using tendsto_cesaro_const 1
  refine ⟨p, 1 / 2, 1 / 2, 1, 1, 1 / 16, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hprob, hent, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let m : ℕ := max N 1
  let n : ℕ := 2 * m
  have hm1 : 1 ≤ m := le_max_right N 1
  have hn_ge : N ≤ n := le_trans (le_max_left N 1) (by omega)
  have hpow_le : 2 ^ m ≤ Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨C, -, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n → Bool)))
    hpow_le
  have hCreal : (C.card : ℝ) = (2 : ℝ) ^ ((n : ℝ) * (1 / 2 : ℝ)) := by
    rw [hCcard]
    have hexp : ((n : ℝ) * (1 / 2 : ℝ)) = (m : ℝ) := by
      have : n = 2 * m := rfl
      rw [this, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨f₀, _⟩ := hN n hn_ge C hCreal
  have hC2 : 1 < C.card := by
    rw [hCcard]
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm1)
  obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hC2
  have heq : f₀.encode default c₁ = f₀.encode default c₂ := Subsingleton.elim _ _
  exact hcne (f₀.injOn default hc₁ hc₂ heq)

end MainTheorem

end Papers.arxiv_2309_13653

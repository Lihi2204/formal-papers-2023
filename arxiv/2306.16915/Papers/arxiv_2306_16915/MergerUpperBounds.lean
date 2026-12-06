module

/- Source paper attribution (adapted work):
   Adapted from: Swastik Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
   Partitions", arXiv:2306.16915v1, https://arxiv.org/abs/2306.16915v1. Copyright (c) 2023
   Swastik Kopparty and Vishvajeet N, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Extractor.Basic
public import PaperLib.InformationTheory.Extractor.Existence
public import Papers.arxiv_2306_16915.Defs

/-!
# Seeded and Seedless Upper Bounds for Extracting Mergers and Multimergers

Formalization of Section 3 (`results.tex` and
`mergerupperbound.tex`) of Kopparty and Vishvajeet N, *Extracting
Mergers and Projections of Partitions* (`arXiv:2306.16915v1`):
1. **No seedless mergers** (Section 3.1): no seed-length `0` map is a weak or strong
   `ε`-extracting merger for `ε < 1 / 2`.
2. **Extracting merger and multimerger upper bounds** (Sections 3.2–3.3, Theorems 2–3):
   zero-entropy-loss counterexamples at `n = m = 1, t = 2` (`ε < 1 / 3`) and for `Ext₀`,
   min-entropy flattening of `s`-where random sources, zero-entropy-loss weak bounds for all
   `m ≤ n` (resp. `a ≤ n`), strong/average-case-strong upper bounds with truncation length `b ≤ n`,
   and random `E` failure bounds under `uniformMergerMeasure`.
3. **Seedless majority multimerger** (Section 3.4): majority on the first bit of each part is a
   seedless `(1 / Real.sqrt t, t - 1)`-extracting multimerger (`1 / (2 * Real.sqrt t)` for `Odd t`).

## Main declarations

- **Section 3.1**: `not_isWeakExtractingMerger_seed_zero`, `not_isStrongExtractingMerger_seed_zero`,
  `not_isWeakExtractingMerger_of_seed_zero`, `not_isStrongExtractingMerger_of_seed_zero`.
- **Section 3.2 zero-loss counterexamples**: `not_exists_strongExtractingMerger_n_one_t_two`,
  `not_exists_zero_loss_paper_extractor`, `not_exists_zero_loss_paper_avgExtractor`.
- **Sections 3.2 & 3.3**: `isSWhereRandomSource_flatten_isKSource`,
  `exists_isWeakExtractingMultimerger_upper`, `exists_isStrongExtractingMultimerger_upper`,
  `exists_isWeakExtractingMerger_upper`, `exists_isStrongExtractingMerger_upper`,
  `exists_isWeakExtractingMultimerger_mul`, `exists_isStrongExtractingMultimerger_mul`,
  `exists_isWeakExtractingMultimerger_mul_of_le`, `exists_isWeakExtractingMerger_of_le`.
- **Random `E` failure**: `uniformMergerMeasure`, `uniformMergerMeasure_def`,
  `isProbabilityMeasure_uniformMergerMeasure`, `measureReal_forall_seed_exists_zero_ge`,
  `measureReal_not_isWeakExtractingMerger_ge`, `measureReal_not_isStrongExtractingMerger_ge`.
- **Section 3.4**: `seedlessMaj`, `seedlessMaj_def`, `seedlessMaj_apply`,
  `centralBinom_div_four_pow_le`, `isStrongExtractingMultimerger_seedlessMaj_odd`,
  `isWeakExtractingMultimerger_seedlessMaj_odd`, `isStrongExtractingMultimerger_seedlessMaj`,
  `isWeakExtractingMultimerger_seedlessMaj`.
- **Witnesses**: `exists_nontrivial_weakExtractingMerger_upper_witness`,
  `exists_nontrivial_strongExtractingMerger_upper_witness`,
  `exists_nontrivial_strongExtractingMultimerger_upper_witness`,
  `exists_nontrivial_random_merger_failure_witness`, `exists_nontrivial_seedlessMaj_witness`.

## Source correspondence

- `results.tex` (Section 3, Section 3.1, Theorem 1, lines 1–27):
  `not_isWeakExtractingMerger_seed_zero`, `not_isStrongExtractingMerger_seed_zero`,
  `not_isWeakExtractingMerger_of_seed_zero`, `not_isStrongExtractingMerger_of_seed_zero`.
- `mergerupperbound.tex`:
  - Section 3.2, Theorem 2 (lines 2–55): zero-loss weak bound in
    `exists_isWeakExtractingMerger_of_le`, strong/avg-strong slack bounds in
    `exists_isWeakExtractingMerger_upper`, `exists_isStrongExtractingMerger_upper`; strong and
    zero-loss `Ext₀` counterexamples in `not_exists_strongExtractingMerger_n_one_t_two`,
    `not_exists_zero_loss_paper_extractor`, `not_exists_zero_loss_paper_avgExtractor`.
  - Lines 59–64 (random `E` failure): `uniformMergerMeasure`,
    `measureReal_forall_seed_exists_zero_ge`, `measureReal_not_isWeakExtractingMerger_ge`,
    `measureReal_not_isStrongExtractingMerger_ge`.
  - Section 3.3, Theorem 3 (lines 71–83): `isSWhereRandomSource_flatten_isKSource`,
    `exists_isWeakExtractingMultimerger_mul_of_le`, `exists_isWeakExtractingMultimerger_upper`,
    `exists_isStrongExtractingMultimerger_upper`, `exists_isWeakExtractingMultimerger_mul`,
    `exists_isStrongExtractingMultimerger_mul`.
  - Section 3.4 (lines 93–101): `seedlessMaj`, `centralBinom_div_four_pow_le`,
    `isStrongExtractingMultimerger_seedlessMaj_odd`, `isWeakExtractingMultimerger_seedlessMaj_odd`,
    `isStrongExtractingMultimerger_seedlessMaj`, `isWeakExtractingMultimerger_seedlessMaj`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_16915

open InformationTheory

/-! ### Auxiliary 1-bit statistical distance and `Fin 0` seed helpers -/

section Helpers

private lemma univ_fin_one_bool_pair :
    (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) ∧
      (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), ?_⟩
  ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hf : f 0 <;> [left; right] <;> (ext i; rw [Fin.eq_zero i, hf])

private lemma sum_fin_one_bool_toReal (P : PMF (Fin 1 → Bool)) :
    (P fun _ ↦ false).toReal + (P fun _ ↦ true).toReal = 1 := by
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair
  have h1 := P.isProbDist_toProbDist.sum_eq_one
  simp_rw [PMF.toProbDist_apply] at h1; rwa [huniv, Finset.sum_pair hne] at h1

private lemma statisticalDistance_fin_one_bool_eq (P : PMF (Fin 1 → Bool)) :
    Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) =
      |(P fun _ ↦ false).toReal - 1 / 2| := by
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair
  have hsum := sum_fin_one_bool_toReal P
  have hunif : ∀ b : Fin 1 → Bool, (PMF.uniformFintype (Fin 1 → Bool) b).toReal = 1 / 2 :=
    fun b ↦ by rw [PMF.uniformFintype_apply]; simp
  rw [Computability.statisticalDistance_def, huniv, Finset.sum_pair hne, hunif, hunif,
    show (P fun _ ↦ true).toReal - (1 / 2 : ℝ) = -((P fun _ ↦ false).toReal - (1 / 2 : ℝ))
      by linarith, abs_neg]; ring

private lemma statisticalDistance_fin_one_bool_eq_true (P : PMF (Fin 1 → Bool)) :
    Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) =
      |(P fun _ ↦ true).toReal - 1 / 2| := by
  have hsum := sum_fin_one_bool_toReal P
  rw [statisticalDistance_fin_one_bool_eq,
    show (P fun _ ↦ false).toReal - (1 / 2 : ℝ) = -((P fun _ ↦ true).toReal - (1 / 2 : ℝ))
      by linarith, abs_neg]

private lemma statisticalDistance_pure_fin_one_bool (b : Fin 1 → Bool) :
    Computability.statisticalDistance (PMF.pure b) (PMF.uniformFintype (Fin 1 → Bool)) = 1 / 2 := by
  rw [statisticalDistance_fin_one_bool_eq]
  cases hb : b 0
  · rw [show b = fun _ ↦ false from funext fun i ↦ by rw [Fin.eq_zero i, hb],
      PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]; norm_num
  · rw [PMF.pure_apply, ite_eq_right fun h ↦ Bool.false_ne_true ((congrFun h 0).trans hb),
      ENNReal.toReal_zero]; norm_num

private lemma uniform_fin_zero_bind_eq {α γ : Type*} (X : PMF α) (E : α → (Fin 0 → Bool) → γ) :
    (X.bind fun x ↦ (PMF.uniformFintype (Fin 0 → Bool)).map fun j ↦ E x j) =
      X.map fun x ↦ E x Fin.elim0 := by
  have hunif0 : PMF.uniformFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
    ext j; rw [Subsingleton.elim j Fin.elim0, PMF.uniformFintype_apply, Fintype.card_fun,
      Fintype.card_fin, pow_zero, Nat.cast_one, inv_one]; simp [PMF.pure_apply]
  rw [hunif0]; simp only [PMF.pure_map]
  change X.bind (PMF.pure ∘ fun x ↦ E x Fin.elim0) = _; rw [PMF.bind_pure_comp]

private lemma statisticalDistance_map_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : PMF α) (f : α → β) :
    Computability.statisticalDistance (P.map f) (Q.map f) ≤
      Computability.statisticalDistance P Q := by
  simp only [← PMF.bind_pure_comp]; exact Computability.statisticalDistance_bind_le P Q _

end Helpers

/-! ### Section 3.1: Seedless mergers do not exist -/

section SeedlessMergersImpossibility

/-- **Impossibility of seedless weak extracting mergers** (`t = 2`, `m = 1`, `d = 0`): for any
`ε < 1 / 2`, no map `(Fin 2 → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)` is a weak
`ε`-extracting merger. -/
theorem not_isWeakExtractingMerger_seed_zero {n : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (M : (Fin 2 → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)) :
    ¬ IsWeakExtractingMerger ε M := by
  intro hM; rw [isWeakExtractingMerger_iff] at hM
  have hconst : ∀ y : Fin n → Bool, ∃ x : Fin n → Bool, M ![x, y] Fin.elim0 0 = false := fun y ↦ by
    by_contra hnone; push Not at hnone
    have htrue : ∀ x : Fin n → Bool, M ![x, y] Fin.elim0 = fun _ ↦ true := fun x ↦
      funext fun k ↦ by rw [Fin.eq_zero k]; exact Bool.eq_true_of_not_eq_false (hnone x)
    have hdist := hM (pairFirstSource fun _ ↦ y) (isSomewhereRandomSource_pairFirstSource _)
    rw [uniform_fin_zero_bind_eq, pairFirstSource_def, PMF.map_comp,
      show (fun z ↦ M z Fin.elim0) ∘ (fun x ↦ ![x, y]) =
        Function.const (Fin n → Bool) (fun _ ↦ true) from funext htrue,
      PMF.map_const, statisticalDistance_pure_fin_one_bool] at hdist; linarith
  let g : (Fin n → Bool) → Fin n → Bool := fun y ↦ Classical.choose (hconst y)
  have hg : ∀ y : Fin n → Bool, M ![g y, y] Fin.elim0 = fun _ ↦ false := fun y ↦
    funext fun k ↦ by rw [Fin.eq_zero k]; exact Classical.choose_spec (hconst y)
  have hdist := hM (pairSecondSource g) (isSomewhereRandomSource_pairSecondSource g)
  rw [uniform_fin_zero_bind_eq, pairSecondSource_def, PMF.map_comp,
    show (fun z ↦ M z Fin.elim0) ∘ (fun y ↦ ![g y, y]) =
      Function.const (Fin n → Bool) (fun _ ↦ false) from funext hg,
    PMF.map_const, statisticalDistance_pure_fin_one_bool] at hdist; linarith

/-- **Impossibility of seedless strong extracting mergers** (`t = 2`, `m = 1`, `d = 0`): for any
`ε < 1 / 2`, no map `(Fin 2 → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)` is a strong
`ε`-extracting merger. -/
theorem not_isStrongExtractingMerger_seed_zero {n : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (M : (Fin 2 → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)) :
    ¬ IsStrongExtractingMerger ε M := fun h ↦
  not_isWeakExtractingMerger_seed_zero hε M (h.isWeakExtractingMerger_of_seed_zero rfl)

/-- **General impossibility of seedless weak extracting mergers**: for `t ≥ 2`, `m ≥ 1`, `d = 0`,
and `ε < 1 / 2`, no map `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)` is a weak
`ε`-extracting merger. -/
theorem not_isWeakExtractingMerger_of_seed_zero {n t d m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hd : d = 0) {ε : ℝ} (hε : ε < 1 / 2)
    (M : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) :
    ¬ IsWeakExtractingMerger ε M := by
  subst hd; intro hM
  let pad : (Fin 2 → Fin n → Bool) → (Fin t → Fin n → Bool) := fun x i ↦
    if hi : (i : ℕ) < 2 then x ⟨i, hi⟩ else fun _ ↦ false
  let M' : (Fin 2 → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool) := fun x j ↦
    prefixTrunc hm (M (pad x) j)
  refine not_isWeakExtractingMerger_seed_zero hε M' (isWeakExtractingMerger_iff.mpr ?_)
  rintro X ⟨i₀, hi₀⟩
  have hpad : IsSomewhereRandomSource t (X.map pad) := ⟨⟨i₀, lt_of_lt_of_le i₀.isLt ht⟩, by
    rw [PMF.map_comp, show (fun z : Fin t → Fin n → Bool ↦ z ⟨i₀, lt_of_lt_of_le i₀.isLt ht⟩) ∘
      pad = fun x : Fin 2 → Fin n → Bool ↦ x i₀ from funext fun _ ↦ dite_eq_left i₀.isLt, hi₀]⟩
  have hdist := (isWeakExtractingMerger_iff.mp hM) (X.map pad) hpad
  rw [uniform_fin_zero_bind_eq, PMF.map_comp] at hdist
  rw [uniform_fin_zero_bind_eq, show (fun x : Fin 2 → Fin n → Bool ↦ M' x Fin.elim0) =
      prefixTrunc hm ∘ (fun z ↦ M z Fin.elim0) ∘ pad from rfl,
    ← PMF.map_comp, ← map_prefixTrunc_uniformFintype hm]
  exact (statisticalDistance_map_le _ _ (prefixTrunc hm)).trans hdist

/-- **General impossibility of seedless strong extracting mergers**: for `t ≥ 2`, `m ≥ 1`, `d = 0`,
and `ε < 1 / 2`, no map `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)` is a strong
`ε`-extracting merger. -/
theorem not_isStrongExtractingMerger_of_seed_zero {n t d m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hd : d = 0) {ε : ℝ} (hε : ε < 1 / 2)
    (M : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) :
    ¬ IsStrongExtractingMerger ε M := fun h ↦
  not_isWeakExtractingMerger_of_seed_zero ht hm hd hε M (h.isWeakExtractingMerger_of_seed_zero hd)

end SeedlessMergersImpossibility

/-! ### Section 3.2: Zero-entropy-loss counterexamples -/

section MergerUpperBoundErratum

private lemma two_colliding_pairs_bool_two (g : Bool → Bool → Bool) :
    2 ≤ (if g false false = g true false then 1 else 0) +
      (if g false true = g true true then 1 else 0) +
      (if g false false = g false true then 1 else 0) +
      (if g true false = g true true then 1 else 0) +
      (if g false false = g true true then 1 else 0) +
      (if g false true = g true false then 1 else 0) := by
  cases g false false <;> cases g false true <;> cases g true false <;> cases g true true <;> decide

private lemma dist_map_const_half {α : Type*} [Fintype α] [Nonempty α]
    (h : α → Fin 1 → Bool) (c : Fin 1 → Bool) (hc : ∀ x, h x = c) :
    Computability.statisticalDistance ((PMF.uniformFintype α).map h)
      (PMF.uniformFintype (Fin 1 → Bool)) = 1 / 2 := by
  rw [show h = Function.const α c from funext hc, PMF.map_const,
    statisticalDistance_pure_fin_one_bool]

/-- **Zero-entropy-loss counterexample for Theorem 2 (`mergerupperbound.tex`, lines 6–55) at
`n = m = 1, t = 2`**: for any seed length `d` and `ε < 1 / 3`, there is no strong `ε`-extracting
merger `(Fin 2 → Fin 1 → Bool) → (Fin d → Bool) → (Fin 1 → Bool)`. -/
theorem not_exists_strongExtractingMerger_n_one_t_two {d : ℕ} {ε : ℝ} (hε : ε < 1 / 3) :
    ¬ ∃ E : (Fin 2 → Fin 1 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsStrongExtractingMerger ε E := by
  classical
  rintro ⟨E, hE⟩
  let b0 : Fin 1 → Bool := fun _ ↦ false; let b1 : Fin 1 → Bool := fun _ ↦ true
  let X : Fin 6 → PMF (Fin 2 → Fin 1 → Bool) := fun k ↦ match k with
    | 0 => pairFirstSource fun _ ↦ b0 | 1 => pairFirstSource fun _ ↦ b1
    | 2 => pairSecondSource fun _ ↦ b0 | 3 => pairSecondSource fun _ ↦ b1
    | 4 => pairFirstSource id | 5 => pairFirstSource fun x r ↦ !x r
  have hX : ∀ k : Fin 6, IsSomewhereRandomSource 2 (X k) := fun k ↦ by
    fin_cases k <;> first
      | exact isSomewhereRandomSource_pairFirstSource _
      | exact isSomewhereRandomSource_pairSecondSource _
  let bad : Fin 6 → Finset (Fin d → Bool) := fun k ↦ Finset.univ.filter fun j ↦
    ε < Computability.statisticalDistance ((X k).map fun x ↦ E x j)
      (PMF.uniformFintype (Fin 1 → Bool))
  have hbad_le : ∀ k : Fin 6, ((bad k).card : ℝ) ≤ ε * (2 : ℝ) ^ d := fun k ↦ by
    obtain ⟨S, hSc, hSd⟩ := (isStrongExtractingMerger_iff.mp hE) (X k) (hX k)
    have hcard_le : S.card ≤ (Finset.univ : Finset (Fin d → Bool)).card - (bad k).card := by
      simpa [Finset.card_compl] using Finset.card_le_card (s := S) (t := (bad k)ᶜ) fun j hj ↦ by
        simp only [bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact hSd j hj
    have hle := Finset.card_le_univ (bad k)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      at hle hcard_le
    have hcard_real : (S.card : ℝ) + ((bad k).card : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (by omega : S.card + (bad k).card ≤ 2 ^ d)
    linarith
  have hbit_eq : ∀ x : Fin 1 → Bool, x = fun _ ↦ x 0 := fun x ↦ funext fun r ↦ by rw [Fin.eq_zero r]
  have hconst_bad : ∀ (k : Fin 6) (j : Fin d → Bool),
      Computability.statisticalDistance ((X k).map fun x ↦ E x j)
        (PMF.uniformFintype (Fin 1 → Bool)) = 1 / 2 → j ∈ bad k := fun k j hd ↦ by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
  have hj_count : ∀ j : Fin d → Bool,
      2 ≤ (Finset.univ.filter fun k : Fin 6 ↦ j ∈ bad k).card := fun j ↦ by
    let g : Bool → Bool → Bool := fun a b ↦ E ![fun _ ↦ a, fun _ ↦ b] j 0
    have h2 := two_colliding_pairs_bool_two g
    have hmem : ∀ (k : Fin 6) (P : Prop) [Decidable P],
        (P → j ∈ bad k) → (if P then 1 else 0) ≤ if j ∈ bad k then 1 else 0 :=
      fun _ _ _ hP ↦ by split_ifs <;> simp_all
    have hfst : ∀ (k : Fin 6) (f : (Fin 1 → Bool) → Fin 1 → Bool), X k = pairFirstSource f →
        g false ((f b0) 0) = g true ((f b1) 0) → j ∈ bad k := fun k f hXk hg_eq ↦
      hconst_bad k j <| by
        rw [hXk, pairFirstSource_def, PMF.map_comp]
        exact dist_map_const_half _ (E ![b0, f b0] j) fun x ↦ funext fun r ↦ by
          dsimp only [Function.comp_apply]; rw [Fin.eq_zero r]; cases hx : x 0
          · rw [show x = b0 from funext fun s ↦ by rw [Fin.eq_zero s, hx]]
          · rw [show x = b1 from funext fun s ↦ by rw [Fin.eq_zero s, hx],
              hbit_eq (f b1), hbit_eq (f b0)]; exact hg_eq.symm
    have hsnd : ∀ (k : Fin 6) (f : (Fin 1 → Bool) → Fin 1 → Bool), X k = pairSecondSource f →
        g ((f b0) 0) false = g ((f b1) 0) true → j ∈ bad k := fun k f hXk hg_eq ↦
      hconst_bad k j <| by
        rw [hXk, pairSecondSource_def, PMF.map_comp]
        exact dist_map_const_half _ (E ![f b0, b0] j) fun y ↦ funext fun r ↦ by
          dsimp only [Function.comp_apply]; rw [Fin.eq_zero r]; cases hy : y 0
          · rw [show y = b0 from funext fun s ↦ by rw [Fin.eq_zero s, hy]]
          · rw [show y = b1 from funext fun s ↦ by rw [Fin.eq_zero s, hy],
              hbit_eq (f b1), hbit_eq (f b0)]; exact hg_eq.symm
    rw [Finset.card_filter, Fin.sum_univ_six]
    have s0 := hmem 0 _ (hfst 0 (fun _ ↦ b0) rfl); have s1 := hmem 1 _ (hfst 1 (fun _ ↦ b1) rfl)
    have s2 := hmem 2 _ (hsnd 2 (fun _ ↦ b0) rfl); have s3 := hmem 3 _ (hsnd 3 (fun _ ↦ b1) rfl)
    have s4 := hmem 4 _ (hfst 4 id rfl); have s5 := hmem 5 _ (hfst 5 (fun x r ↦ !x r) rfl)
    dsimp only [b0, b1, id] at s0 s1 s2 s3 s4 s5; simp only [Bool.not_false, Bool.not_true] at s5
    omega
  have hsum_nat : 2 * 2 ^ d ≤ ∑ k : Fin 6, (bad k).card := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → Bool))) fun j _ ↦ hj_count j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, Finset.card_filter] at hle
    rw [Finset.sum_comm] at hle; simpa [mul_comm, Finset.sum_boole] using hle
  have hsum_real : (2 : ℝ) * (2 : ℝ) ^ d ≤ ∑ k : Fin 6, ((bad k).card : ℝ) := by
    exact_mod_cast hsum_nat
  have hub : ∑ k : Fin 6, ((bad k).card : ℝ) ≤ 6 * (ε * (2 : ℝ) ^ d) :=
    (Finset.sum_le_sum fun k _ ↦ hbad_le k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  nlinarith

/-- **Zero-entropy-loss impossibility for the proof's claimed strong extractor `Ext₀`**: for
`t ≥ 2`, `m ≥ 1`, any `d`, and `ε < 1 / 12`, no strong `(m, ε)`-extractor
`(Fin (m * t) → Bool) → (Fin d → Bool) → (Fin m → Bool)` exists. -/
theorem not_exists_zero_loss_paper_extractor {t m d : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    {ε : ℝ} (hε : ε < 1 / 12) :
    ¬ ∃ Ext₀ : (Fin (m * t) → Bool) → (Fin d → Bool) → (Fin m → Bool),
      IsStrongExtractor (m : ℝ) ε Ext₀ :=
  not_exists_bitstring_isStrongExtractor_eq hm (by nlinarith) le_rfl hε

/-- **Zero-entropy-loss impossibility for average-case strong extractors on `{0,1}^{m*t}`**: for
`t ≥ 2`, `m ≥ 1`, any `d`, and `ε < 1 / 6`, no average-case strong `(m, ε)`-extractor
`(Fin (m * t) → Bool) → (Fin d → Bool) → (Fin m → Bool)` exists. -/
theorem not_exists_zero_loss_paper_avgExtractor {t m d : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    {ε : ℝ} (hε : ε < 1 / 6) :
    ¬ ∃ Ext₀ : (Fin (m * t) → Bool) → (Fin d → Bool) → (Fin m → Bool),
      IsAvgStrongExtractor (m : ℝ) ε Ext₀ :=
  not_exists_bitstring_isAvgStrongExtractor_eq hm (by nlinarith) le_rfl hε

end MergerUpperBoundErratum

/-! ### Sections 3.2 & 3.3: Min-entropy bridge and repaired upper bounds -/

section ExtractingMergerUpperBounds

/-- An `s`-where random source on `Fin t` parts satisfies `1 ≤ s ≤ t`. -/
theorem IsSWhereRandomSource.le_parts {D : Type*} [Fintype D] [Nonempty D] {t s : ℕ}
    {X : PMF (Fin t → D)} (hX : IsSWhereRandomSource t s X) : 1 ≤ s ∧ s ≤ t :=
  ⟨hX.1, let ⟨_, ι, _⟩ := hX; by simpa using Fintype.card_le_of_injective ι ι.injective⟩

/-- Any `t`-part `s`-where random source `X : PMF (Fin t → Fin b → Bool)` is an `(s * b)`-source. -/
theorem IsSWhereRandomSource.isKSource {t s b : ℕ} {X : PMF (Fin t → Fin b → Bool)}
    (hX : IsSWhereRandomSource t s X) : IsKSource ((s * b : ℕ) : ℝ) X := by
  obtain ⟨_, ι, hι⟩ := hX; intro x₀
  let proj : (Fin t → Fin b → Bool) → (Fin s → Fin b → Bool) := fun x j ↦ x (ι j)
  have hle : X x₀ ≤ (X.map proj) (proj x₀) := by
    rw [PMF.map_apply, tsum_fintype]
    have hmem := Finset.single_le_sum
      (f := fun x ↦ @ite ℝ≥0∞ (proj x₀ = proj x) (Classical.propDecidable _) (X x) 0)
      (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)
    rwa [ite_eq_left rfl] at hmem
  rw [hι, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm b s] at hle
  have hreal : (X x₀).toReal ≤ (((2 ^ (s * b) : ℕ) : ℝ))⁻¹ := by
    simpa [ENNReal.toReal_inv, ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hle
  exact hreal.trans_eq (by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, Nat.cast_pow,
    Nat.cast_ofNat])

/-- Pushing forward a `k`-source along a bijection preserves `IsKSource k`. -/
theorem isKSource_map_equiv {α β : Type*} {k : ℝ} {p : PMF α}
    (hp : IsKSource k p) (e : α ≃ β) : IsKSource k (p.map e) := fun y ↦ by
  have heq : (p.map e) y = p (e.symm y) := by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro a ha; have hne : y ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm; simp [hne]
  rw [heq]; exact hp (e.symm y)

/-- **Min-entropy bridge for `s`-where random sources**: flattening `X : PMF (Fin t → Fin b → Bool)`
satisfying `IsSWhereRandomSource t s X` along `e : Fin t × Fin b ≃ Fin (t * b)` produces an
`(s * b)`-source on `Fin (t * b) → Bool`. -/
theorem isSWhereRandomSource_flatten_isKSource {t s b : ℕ} (e : (Fin t × Fin b) ≃ Fin (t * b))
    {X : PMF (Fin t → Fin b → Bool)} (hX : IsSWhereRandomSource t s X) :
    IsKSource ((s * b : ℕ) : ℝ) (X.map fun x k ↦ x (e.symm k).1 (e.symm k).2) :=
  isKSource_map_equiv hX.isKSource
    { toFun := fun x k ↦ x (e.symm k).1 (e.symm k).2, invFun := fun y i r ↦ y (e (i, r))
      left_inv := fun x ↦ funext fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun y ↦ funext fun _ ↦ by simp }

private lemma pmf_prod_map_eq_bind {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.prod q).map (fun xy ↦ f xy.1 xy.2) = p.bind fun x ↦ q.map fun y ↦ f x y := by
  ext z; simp only [PMF.map_apply, PMF.bind_apply, PMF.prod_apply]; rw [tsum_prod']
  refine tsum_congr fun x ↦ ?_; rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by split_ifs <;> ring

private lemma sub_mul_cast_eq {t s b : ℕ} (hst : s ≤ t) :
    ((t * b : ℕ) : ℝ) - ((s * b : ℕ) : ℝ) = (((t - s) * b : ℕ) : ℝ) := by
  rw [← Nat.cast_sub (Nat.mul_le_mul_right b hst), Nat.sub_mul]

/-- **Repaired Section 3.3 weak extracting multimerger existence**: for `1 ≤ s`, `s < t`, `b ≤ n`,
`0 < ε ≤ 1`, and `(m : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ s * b`, there exist seed length
`d ≤ Real.logb 2 ((t - s) * b + 1) + 2 * Real.logb 2 (1 / ε) + 3` and a weak `(ε, s)`-extracting
multimerger `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_isWeakExtractingMultimerger_upper {n t s b m : ℕ} (hs : 1 ≤ s) (hst : s < t)
    (hbn : b ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ ((s * b : ℕ) : ℝ)) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * b : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsWeakExtractingMultimerger ε s E := by
  have hk0 : (0 : ℝ) ≤ ((s * b : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_nonneg (zero_le_one.trans (by exact_mod_cast hs)) (Nat.cast_nonneg b)
  have hle : ((s * b : ℕ) : ℝ) ≤ ((t * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right b hst.le
  obtain ⟨d, hd, Ext, hExt⟩ := exists_bitstring_isAvgStrongExtractor (n' := t * b) (m := m)
    (k := ((s * b : ℕ) : ℝ)) hk0 hle hε0 hε1 hm
  rw [sub_mul_cast_eq hst.le] at hd
  let e := finProdFinEquiv (m := t) (n := b)
  let flatten : (Fin t → Fin b → Bool) → (Fin (t * b) → Bool) :=
    fun y k ↦ y (e.symm k).1 (e.symm k).2
  let trunc : (Fin t → Fin n → Bool) → (Fin t → Fin b → Bool) := fun x i ↦ prefixTrunc hbn (x i)
  refine ⟨d, hd, fun x j ↦ Ext (flatten (trunc x)) j, isWeakExtractingMultimerger_iff.mpr ?_⟩
  intro X hX
  have hdist := hExt.isWeakExtractor ((X.map trunc).map flatten)
    (isSWhereRandomSource_flatten_isKSource e (hX.truncate hbn))
  rw [pmf_prod_map_eq_bind] at hdist; simpa [PMF.bind_map, Function.comp_def] using hdist

/-- **Repaired Section 3.3 strong extracting multimerger existence**: for `1 ≤ s`, `s < t`, `b ≤ n`,
`0 < ε ≤ 1`, and `(m : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ s * b`, there exist seed length
`d ≤ Real.logb 2 ((t - s) * b + 1) + 4 * Real.logb 2 (1 / ε) + 3` and a strong `(ε, s)`-extracting
multimerger `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_isStrongExtractingMultimerger_upper {n t s b m : ℕ} (hs : 1 ≤ s) (hst : s < t)
    (hbn : b ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ ((s * b : ℕ) : ℝ)) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * b : ℕ) : ℝ) + 1) + 4 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsStrongExtractingMultimerger ε s E := by
  classical
  have hk0 : (0 : ℝ) ≤ ((s * b : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_nonneg (zero_le_one.trans (by exact_mod_cast hs)) (Nat.cast_nonneg b)
  have hle : ((s * b : ℕ) : ℝ) ≤ ((t * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right b hst.le
  obtain ⟨d, hd, Ext, hExt⟩ := exists_bitstring_isStrongExtractor (n' := t * b) (m := m)
    (k := ((s * b : ℕ) : ℝ)) hk0 hle hε0 hε1 hm
  rw [sub_mul_cast_eq hst.le] at hd
  let e := finProdFinEquiv (m := t) (n := b)
  let flatten : (Fin t → Fin b → Bool) → (Fin (t * b) → Bool) :=
    fun y k ↦ y (e.symm k).1 (e.symm k).2
  let trunc : (Fin t → Fin n → Bool) → (Fin t → Fin b → Bool) := fun x i ↦ prefixTrunc hbn (x i)
  let E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool) :=
    fun x j ↦ Ext (flatten (trunc x)) j
  refine ⟨d, hd, E, isStrongExtractingMultimerger_iff.mpr fun X hX ↦ ?_⟩
  let X'' := (X.map trunc).map flatten
  have hgood := (isStrongExtractor_iff_good_fraction.mp hExt) X''
    (isSWhereRandomSource_flatten_isKSource e (hX.truncate hbn))
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] at hgood
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  refine ⟨Finset.univ.filter fun j ↦ Computability.statisticalDistance
    (X''.map fun y ↦ Ext y j) (PMF.uniformFintype (Fin m → Bool)) ≤ ε,
    (le_div_iff₀ h2d_pos).mp hgood, fun j hj ↦ ?_⟩
  rw [show (X.map fun x ↦ E x j) = X''.map fun y ↦ Ext y j by simp only [X'', E, PMF.map_comp]; rfl]
  exact (Finset.mem_filter.mp hj).2

/-- **Repaired Section 3.2 weak extracting merger existence**: for `t ≥ 2`, `b ≤ n`, `0 < ε ≤ 1`,
and `(m : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ b`, there exist seed length
`d ≤ Real.logb 2 ((t - 1) * b + 1) + 2 * Real.logb 2 (1 / ε) + 3` and a weak `ε`-extracting
merger `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_isWeakExtractingMerger_upper {n t b m : ℕ} (ht : 2 ≤ t) (hbn : b ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : (m : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ b) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - 1) * b : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsWeakExtractingMerger ε E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isWeakExtractingMultimerger_upper le_rfl ht hbn hε0 hε1
    (by simpa [one_mul] using hm)
  exact ⟨d, hd, E, isWeakExtractingMultimerger_one_iff.mp hE⟩

/-- **Repaired Section 3.2 strong extracting merger existence**: for `t ≥ 2`, `b ≤ n`,
`0 < ε ≤ 1`, and `(m : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ b`, there exist seed length
`d ≤ Real.logb 2 ((t - 1) * b + 1) + 4 * Real.logb 2 (1 / ε) + 3` and a strong `ε`-extracting
merger `(Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`. -/
theorem exists_isStrongExtractingMerger_upper {n t b m : ℕ} (ht : 2 ≤ t) (hbn : b ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : (m : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ b) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - 1) * b : ℕ) : ℝ) + 1) + 4 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsStrongExtractingMerger ε E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isStrongExtractingMultimerger_upper le_rfl ht hbn hε0 hε1
    (by simpa [one_mul] using hm)
  exact ⟨d, hd, E, isStrongExtractingMultimerger_one_iff.mp hE⟩

private lemma mul_output_bound {s b a : ℕ} {c ε : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (ha : (a : ℝ) + c * Real.logb 2 (1 / ε) + 1 ≤ b) :
    ((s * a : ℕ) : ℝ) + c * Real.logb 2 (1 / ε) + 1 ≤ ((s * b : ℕ) : ℝ) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hloss : 0 ≤ c * Real.logb 2 (1 / ε) + 1 :=
    add_nonneg (mul_nonneg hc (Real.logb_nonneg one_lt_two ((one_le_div hε0).mpr hε1))) zero_le_one
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (a : ℝ) + (c * Real.logb 2 (1 / ε) + 1) ≤ b) (by positivity : (0 : ℝ) ≤ s)
  have h1 := le_mul_of_one_le_left hloss hs1; push_cast; linarith

/-- **Product-length specialization (`m = s * a`) for weak extracting multimergers**: for
`1 ≤ s < t`, `b ≤ n`, `0 < ε ≤ 1`, and `(a : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ b`, there exists a
weak `(ε, s)`-extracting multimerger outputting `s * a` bits with seed length
`d ≤ Real.logb 2 ((t - s) * b + 1) + 2 * Real.logb 2 (1 / ε) + 3`. -/
theorem exists_isWeakExtractingMultimerger_mul {n t s b a : ℕ} (hs : 1 ≤ s) (hst : s < t)
    (hbn : b ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ha : (a : ℝ) + 2 * Real.logb 2 (1 / ε) + 1 ≤ b) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * b : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin (s * a) → Bool),
        IsWeakExtractingMultimerger ε s E :=
  exists_isWeakExtractingMultimerger_upper hs hst hbn hε0 hε1
    (mul_output_bound hs (by norm_num) hε0 hε1 ha)

/-- **Product-length specialization (`m = s * a`) for strong extracting multimergers**: for
`1 ≤ s < t`, `b ≤ n`, `0 < ε ≤ 1`, and `(a : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ b`, there exists a
strong `(ε, s)`-extracting multimerger outputting `s * a` bits with seed length
`d ≤ Real.logb 2 ((t - s) * b + 1) + 4 * Real.logb 2 (1 / ε) + 3`. -/
theorem exists_isStrongExtractingMultimerger_mul {n t s b a : ℕ} (hs : 1 ≤ s) (hst : s < t)
    (hbn : b ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ha : (a : ℝ) + 4 * Real.logb 2 (1 / ε) + 1 ≤ b) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * b : ℕ) : ℝ) + 1) + 4 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin (s * a) → Bool),
        IsStrongExtractingMultimerger ε s E :=
  exists_isStrongExtractingMultimerger_upper hs hst hbn hε0 hε1
    (mul_output_bound hs (by norm_num) hε0 hε1 ha)

/-- **Zero-entropy-loss weak extracting multimerger existence (Theorem 3,
`mergerupperbound.tex`, lines 76–83)**: for `1 ≤ s < t`, `a ≤ n`, `m ≤ s * a`, and `0 < ε ≤ 1`,
truncating each input block to `a` bits yields a weak `(ε, s)`-extracting multimerger with seed
length `d ≤ Real.logb 2 ((t - s) * a + 1) + 2 * Real.logb 2 (1 / ε) + 3`. -/
theorem exists_isWeakExtractingMultimerger_of_le {n t s a m : ℕ} (_hs : 1 ≤ s) (hst : s < t)
    (han : a ≤ n) (hm : m ≤ s * a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * a : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsWeakExtractingMultimerger ε s E := by
  have hk0 : (0 : ℝ) ≤ ((s * a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : ((s * a : ℕ) : ℝ) ≤ ((t * a : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right a hst.le
  have hlog : (1 : ℝ) ≤ Real.logb 2 (((t * a : ℕ) : ℝ) - ((s * a : ℕ) : ℝ) + 3) := by
    rw [sub_mul_cast_eq hst.le, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have hnn : (0 : ℝ) ≤ ((t - s : ℕ) : ℝ) * (a : ℝ) := by positivity
    norm_num; linarith
  have hm_real : (m : ℝ) ≤
      ((s * a : ℕ) : ℝ) + Real.logb 2 (((t * a : ℕ) : ℝ) - ((s * a : ℕ) : ℝ) + 3) - 1 := by
    have hm_le : (m : ℝ) ≤ ((s * a : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨d, hd, Ext, hExt⟩ := exists_bitstring_isWeakExtractor (n' := t * a) (m := m)
    (k := ((s * a : ℕ) : ℝ)) hk0 hle hε0 hε1 hm_real
  rw [sub_mul_cast_eq hst.le] at hd
  let e := finProdFinEquiv (m := t) (n := a)
  let flatten : (Fin t → Fin a → Bool) → (Fin (t * a) → Bool) :=
    fun y k ↦ y (e.symm k).1 (e.symm k).2
  let trunc : (Fin t → Fin n → Bool) → (Fin t → Fin a → Bool) := fun x i ↦ prefixTrunc han (x i)
  refine ⟨d, hd, fun x j ↦ Ext (flatten (trunc x)) j, isWeakExtractingMultimerger_iff.mpr ?_⟩
  intro X hX
  have hdist := hExt ((X.map trunc).map flatten)
    (isSWhereRandomSource_flatten_isKSource e (hX.truncate han))
  rw [pmf_prod_map_eq_bind] at hdist; simpa [PMF.bind_map, Function.comp_def] using hdist

/-- **Product-length zero-entropy-loss weak multimerger (`m = s * a`, Theorem 3,
`mergerupperbound.tex`, lines 76–83)**: for `1 ≤ s < t`, `a ≤ n`, and `0 < ε ≤ 1`, there exists
a weak `(ε, s)`-extracting multimerger outputting `s * a` bits with seed length
`d ≤ Real.logb 2 ((t - s) * a + 1) + 2 * Real.logb 2 (1 / ε) + 3`. -/
theorem exists_isWeakExtractingMultimerger_mul_of_le {n t s a : ℕ} (hs : 1 ≤ s) (hst : s < t)
    (han : a ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - s) * a : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin (s * a) → Bool),
        IsWeakExtractingMultimerger ε s E :=
  exists_isWeakExtractingMultimerger_of_le hs hst han le_rfl hε0 hε1

/-- **Zero-entropy-loss weak extracting merger existence (Theorem 2, `mergerupperbound.tex`,
lines 6–55)**: for `2 ≤ t`, any `m ≤ n`, and `0 < ε ≤ 1`, truncating each input block to `m` bits
yields a weak `ε`-extracting merger outputting `m` bits with seed length
`d ≤ Real.logb 2 ((t - 1) * m + 1) + 2 * Real.logb 2 (1 / ε) + 3`. -/
theorem exists_isWeakExtractingMerger_of_le {n t m : ℕ} (ht : 2 ≤ t) (hmn : m ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.logb 2 ((((t - 1) * m : ℕ) : ℝ) + 1) + 2 * Real.logb 2 (1 / ε) + 3 ∧
      ∃ E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
        IsWeakExtractingMerger ε E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isWeakExtractingMultimerger_of_le
    (s := 1) (a := m) (m := m) le_rfl ht hmn (by simp) hε0 hε1
  exact ⟨d, hd, E, isWeakExtractingMultimerger_one_iff.mp hE⟩

end ExtractingMergerUpperBounds

/-! ### Section 3.2: Random functions fail to be extracting mergers -/

section RandomMergerFailure

private noncomputable def uniformSeedFnMeasure (d : ℕ) :
    MeasureTheory.Measure ((Fin d → Bool) → (Fin 1 → Bool)) :=
  MeasureTheory.Measure.pi fun _ : Fin d → Bool ↦
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Bool))

private lemma isProbabilityMeasure_uniformSeedFnMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformSeedFnMeasure d) := by
  have inst_ν := isProbabilityMeasure_uniformOfFinset
    (Finset.univ : Finset (Fin 1 → Bool)) Finset.univ_nonempty
  rw [uniformSeedFnMeasure]; infer_instance

private lemma uniformBitMeasure_singleton (b : Fin 1 → Bool) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Bool)) {b} =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one,
    Nat.cast_ofNat]

/-- Uniform product probability measure on
`(Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool)` via `MeasureTheory.Measure.pi` and
`MeasureTheory.Measure.uniformOfFinset`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformMergerMeasure (n d : ℕ) :
    MeasureTheory.Measure ((Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool)) :=
  MeasureTheory.Measure.pi fun _ : Fin 2 → Fin n → Bool ↦
    MeasureTheory.Measure.pi fun _ : Fin d → Bool ↦
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Bool))

/-- Definitional unfolding of `uniformMergerMeasure`. -/
theorem uniformMergerMeasure_def (n d : ℕ) :
    uniformMergerMeasure n d =
      MeasureTheory.Measure.pi fun _ : Fin 2 → Fin n → Bool ↦
        MeasureTheory.Measure.pi fun _ : Fin d → Bool ↦
          MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Bool)) := rfl

/-- `uniformMergerMeasure n d` is a probability measure. -/
theorem isProbabilityMeasure_uniformMergerMeasure (n d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformMergerMeasure n d) := by
  have inst_μ := isProbabilityMeasure_uniformSeedFnMeasure d
  change MeasureTheory.IsProbabilityMeasure
    (MeasureTheory.Measure.pi fun _ ↦ uniformSeedFnMeasure d); infer_instance

private lemma prod_indicator_first_eq {n : ℕ} {α : Type*} [CommMonoid α]
    (x : Fin n → Bool) (c : α) :
    (∏ z : Fin 2 → Fin n → Bool, if z 0 = x then c else 1) = c ^ (2 ^ n) := by
  classical
  let e : (Fin 2 → Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun z ↦ (z 0, z 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Prod.ext rfl rfl }
  have heq : (∏ z : Fin 2 → Fin n → Bool, if z 0 = x then c else 1) =
      ∏ p : (Fin n → Bool) × (Fin n → Bool), if p.1 = x then c else 1 :=
    e.prod_comp (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ if p.1 = x then c else 1)
  rw [heq, Fintype.prod_prod_type]
  have hinner : ∀ a : Fin n → Bool, (∏ _b : Fin n → Bool, if a = x then c else (1 : α)) =
      if a = x then c ^ (2 ^ n) else 1 := fun a ↦ by
    by_cases ha : a = x <;> simp [ha, Finset.prod_const]
  simp_rw [hinner]; rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ x)]

private lemma uniformMergerMeasure_pi_col_eq {n d : ℕ} (x : Fin n → Bool)
    (T : Set ((Fin d → Bool) → (Fin 1 → Bool))) :
    uniformMergerMeasure n d
        (Set.univ.pi fun z : Fin 2 → Fin n → Bool ↦ if z 0 = x then T else Set.univ) =
      (uniformSeedFnMeasure d T) ^ (2 ^ n) := by
  classical
  have inst_μ := isProbabilityMeasure_uniformSeedFnMeasure d
  change (MeasureTheory.Measure.pi fun _ : Fin 2 → Fin n → Bool ↦ uniformSeedFnMeasure d) _ = _
  rw [MeasureTheory.Measure.pi_pi]
  have hterm : ∀ z : Fin 2 → Fin n → Bool,
      uniformSeedFnMeasure d (if z 0 = x then T else Set.univ) =
        if z 0 = x then uniformSeedFnMeasure d T else 1 := fun z ↦ by
    by_cases hz : z 0 = x
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz, MeasureTheory.measure_univ]
  simp_rw [hterm]; exact prod_indicator_first_eq x (uniformSeedFnMeasure d T)

private lemma measureReal_good_of_compl_union {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype ι] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {good : Set Ω} {bad : ι → Set Ω} {p : ℝ}
    (hcompl : goodᶜ = ⋃ i : ι, bad i) (hbad : ∀ i, P.real (bad i) = p) :
    1 - (Fintype.card ι : ℝ) * p ≤ P.real good := by
  have hunion : P.real goodᶜ ≤ (Fintype.card ι : ℝ) * p := by
    rw [hcompl]; exact (MeasureTheory.measureReal_iUnion_fintype_le _).trans_eq
      (by simp [hbad, Finset.sum_const, nsmul_eq_mul])
  have hcomp_eq := MeasureTheory.measureReal_compl (μ := P) (Set.toFinite good).measurableSet
  rw [MeasureTheory.probReal_univ] at hcomp_eq; linarith

private lemma col_event_eq_pi {n d : ℕ} (x : Fin n → Bool)
    (T : Set ((Fin d → Bool) → (Fin 1 → Bool))) :
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool) |
        ∀ y : Fin n → Bool, E ![x, y] ∈ T} =
      Set.univ.pi fun z : Fin 2 → Fin n → Bool ↦ if z 0 = x then T else Set.univ := by
  ext E; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  refine ⟨fun h z ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hz : z 0 = x
    · rw [ite_eq_left hz, show z = ![x, z 1] from funext fun i ↦ by fin_cases i <;> simp [hz]]
      exact h (z 1)
    · rw [ite_eq_right hz]; trivial
  · have hz := h ![x, y]; rwa [Matrix.cons_val_zero, ite_eq_left rfl] at hz

/-- **Uniformly random `E` hits `0` for every `(j, x)`**: under `uniformMergerMeasure n d`,
with probability at least `1 - 2 ^ (d + n) * 2⁻¹ ^ (2 ^ n)`, for every seed `j` and first part
`x`, there exists a second part `y` with `E ![x, y] j 0 = false`. -/
theorem measureReal_forall_seed_exists_zero_ge (n d : ℕ) :
    1 - (2 : ℝ) ^ (d + n) * (2 : ℝ)⁻¹ ^ (2 ^ n) ≤
      (uniformMergerMeasure n d).real
        {E | ∀ (j : Fin d → Bool) (x : Fin n → Bool),
          ∃ y : Fin n → Bool, E ![x, y] j 0 = false} := by
  have inst_P := isProbabilityMeasure_uniformMergerMeasure n d
  have inst_ν := isProbabilityMeasure_uniformOfFinset
    (Finset.univ : Finset (Fin 1 → Bool)) Finset.univ_nonempty
  let bad : (Fin d → Bool) × (Fin n → Bool) →
      Set ((Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool)) := fun p ↦
    {E | ∀ y : Fin n → Bool, E ![p.2, y] p.1 0 = true}
  have hbad_meas : ∀ p, (uniformMergerMeasure n d).real (bad p) = (2 : ℝ)⁻¹ ^ (2 ^ n) := by
    rintro ⟨j, x⟩; classical
    let T : Set ((Fin d → Bool) → (Fin 1 → Bool)) :=
      Set.univ.pi fun j' : Fin d → Bool ↦ if j' = j then {fun _ ↦ true} else Set.univ
    have hbad_T : bad (j, x) = {E | ∀ y : Fin n → Bool, E ![x, y] ∈ T} := by
      ext E; simp only [bad, T, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun h y j' ↦ ?_, fun h y ↦ ?_⟩
      · by_cases hj' : j' = j
        · subst hj'; rw [ite_eq_left rfl, Set.mem_singleton_iff]
          exact funext fun k ↦ by rw [Fin.eq_zero k]; exact h y
        · rw [ite_eq_right hj']; trivial
      · have hj := h y j; rw [ite_eq_left rfl, Set.mem_singleton_iff] at hj; exact congrFun hj 0
    have hμT : uniformSeedFnMeasure d T = (2 : ℝ≥0∞)⁻¹ := by
      rw [uniformSeedFnMeasure, MeasureTheory.Measure.pi_pi]
      have hfac : ∀ j' : Fin d → Bool,
          MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Bool))
            (if j' = j then {fun _ ↦ true} else Set.univ) = if j' = j then (2 : ℝ≥0∞)⁻¹ else 1 :=
        fun j' ↦ by
          by_cases hj' : j' = j
          · rw [ite_eq_left hj', ite_eq_left hj', uniformBitMeasure_singleton]
          · rw [ite_eq_right hj', ite_eq_right hj', MeasureTheory.measure_univ]
      simp_rw [hfac]; rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ j)]
    rw [MeasureTheory.measureReal_def, hbad_T, col_event_eq_pi, uniformMergerMeasure_pi_col_eq,
      hμT]; simp [ENNReal.toReal_pow]
  simpa [Fintype.card_prod, ← pow_add] using measureReal_good_of_compl_union
    (P := uniformMergerMeasure n d) (good := {E | ∀ (j : Fin d → Bool) (x : Fin n → Bool),
      ∃ y : Fin n → Bool, E ![x, y] j 0 = false}) (by ext E; simp [bad]) hbad_meas

private lemma measureReal_forall_x_exists_y_forall_seed_ge (n d : ℕ) :
    1 - (2 ^ n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (2 ^ d)) ^ (2 ^ n) ≤
      (uniformMergerMeasure n d).real
        {E | ∀ x : Fin n → Bool, ∃ y : Fin n → Bool,
          ∀ j : Fin d → Bool, E ![x, y] j 0 = false} := by
  have inst_P := isProbabilityMeasure_uniformMergerMeasure n d
  have inst_μ := isProbabilityMeasure_uniformSeedFnMeasure d
  have inst_ν := isProbabilityMeasure_uniformOfFinset
    (Finset.univ : Finset (Fin 1 → Bool)) Finset.univ_nonempty
  let T : Set ((Fin d → Bool) → (Fin 1 → Bool)) := {g | ∃ j : Fin d → Bool, g j 0 = true}
  have hT_compl : Tᶜ = Set.univ.pi fun _ : Fin d → Bool ↦ {fun _ ↦ false} := by
    ext g; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Bool.not_eq_true,
      Set.mem_pi, Set.mem_univ, true_implies, Set.mem_singleton_iff]
    exact ⟨fun h j ↦ funext fun k ↦ by rw [Fin.eq_zero k]; exact h j, fun h j ↦ congrFun (h j) 0⟩
  have hμTc : uniformSeedFnMeasure d Tᶜ = (2 : ℝ≥0∞)⁻¹ ^ (2 ^ d) := by
    rw [hT_compl, uniformSeedFnMeasure, MeasureTheory.Measure.pi_pi]
    simp_rw [uniformBitMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hμT_real : (uniformSeedFnMeasure d T).toReal = 1 - (2 : ℝ)⁻¹ ^ (2 ^ d) := by
    have h1 := MeasureTheory.measureReal_compl (μ := uniformSeedFnMeasure d)
      (Set.toFinite T).measurableSet
    rw [MeasureTheory.probReal_univ, MeasureTheory.measureReal_def,
      MeasureTheory.measureReal_def, hμTc, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h1; linarith
  let noConst : (Fin n → Bool) →
      Set ((Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool)) := fun x ↦
    {E | ∀ y : Fin n → Bool, E ![x, y] ∈ T}
  have hnoConst_meas : ∀ x,
      (uniformMergerMeasure n d).real (noConst x) = (1 - (2 : ℝ)⁻¹ ^ (2 ^ d)) ^ (2 ^ n) :=
    fun x ↦ by
      dsimp only [noConst]
      rw [MeasureTheory.measureReal_def, col_event_eq_pi, uniformMergerMeasure_pi_col_eq,
        ENNReal.toReal_pow, hμT_real]
  simpa using measureReal_good_of_compl_union (P := uniformMergerMeasure n d)
    (good := {E | ∀ x : Fin n → Bool, ∃ y : Fin n → Bool,
      ∀ j : Fin d → Bool, E ![x, y] j 0 = false}) (by ext E; simp [noConst, T]) hnoConst_meas

private lemma subset_not_mergers_of_forall_x_exists_y {n d : ℕ} {ε : ℝ} (hε : ε < 1 / 2) :
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool) |
      ∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∀ j : Fin d → Bool, E ![x, y] j 0 = false} ⊆
      {E | ¬ IsWeakExtractingMerger ε E} ∧
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool) |
      ∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∀ j : Fin d → Bool, E ![x, y] j 0 = false} ⊆
      {E | ¬ IsStrongExtractingMerger ε E} := by
  have hpair : ∀ (E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin 1 → Bool)),
      (∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∀ j : Fin d → Bool, E ![x, y] j 0 = false) →
      ∃ f : (Fin n → Bool) → (Fin n → Bool), ∀ j : Fin d → Bool,
        ((pairFirstSource f).map fun x ↦ E x j) = PMF.pure (fun _ ↦ false) := fun E hE ↦ by
    let f : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Classical.choose (hE x)
    refine ⟨f, fun j ↦ ?_⟩
    have hf : ∀ x : Fin n → Bool, E ![x, f x] j = fun _ ↦ false := fun x ↦
      funext fun k ↦ by rw [Fin.eq_zero k]; exact Classical.choose_spec (hE x) j
    rw [pairFirstSource_def, PMF.map_comp,
      show (fun z ↦ E z j) ∘ (fun x ↦ ![x, f x]) = Function.const (Fin n → Bool) (fun _ ↦ false)
        from funext hf, PMF.map_const]
  refine ⟨fun E hE hW ↦ ?_, fun E hE hS ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hpair E hE
    have hdist := (isWeakExtractingMerger_iff.mp hW) (pairFirstSource f)
      (isSomewhereRandomSource_pairFirstSource f)
    rw [bind_uniformFintype_map_comm] at hdist
    have hconst : ((PMF.uniformFintype (Fin d → Bool)).bind fun j ↦
        (pairFirstSource f).map fun x ↦ E x j) = PMF.pure (fun _ ↦ false) := by
      simp_rw [hf]; ext z; rw [PMF.bind_apply, tsum_fintype, ← Finset.sum_mul]
      rw [(tsum_fintype _).symm.trans (PMF.uniformFintype (Fin d → Bool)).tsum_coe, one_mul]
    rw [hconst, statisticalDistance_pure_fin_one_bool] at hdist; linarith
  · obtain ⟨f, hf⟩ := hpair E hE
    obtain ⟨S, hSc, hSd⟩ := (isStrongExtractingMerger_iff.mp hS) (pairFirstSource f)
      (isSomewhereRandomSource_pairFirstSource f)
    have hpos : (0 : ℝ) < (S.card : ℝ) := by
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      nlinarith
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hdist := hSd j hj; rw [hf j, statisticalDistance_pure_fin_one_bool] at hdist; linarith

/-- **Random functions fail to be weak extracting mergers**: for `ε < 1 / 2`, under
`uniformMergerMeasure n d`, `E` fails `IsWeakExtractingMerger ε E` with probability at least
`1 - 2 ^ n * (1 - 2⁻¹ ^ (2 ^ d)) ^ (2 ^ n)`. -/
theorem measureReal_not_isWeakExtractingMerger_ge (n d : ℕ) {ε : ℝ} (hε : ε < 1 / 2) :
    1 - (2 ^ n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (2 ^ d)) ^ (2 ^ n) ≤
      (uniformMergerMeasure n d).real {E | ¬ IsWeakExtractingMerger ε E} := by
  have inst_P := isProbabilityMeasure_uniformMergerMeasure n d
  exact (measureReal_forall_x_exists_y_forall_seed_ge n d).trans
    (MeasureTheory.measureReal_mono (subset_not_mergers_of_forall_x_exists_y hε).1)

/-- **Random functions fail to be strong extracting mergers**: for `ε < 1 / 2`, under
`uniformMergerMeasure n d`, `E` fails `IsStrongExtractingMerger ε E` with probability at least
`1 - 2 ^ n * (1 - 2⁻¹ ^ (2 ^ d)) ^ (2 ^ n)`. -/
theorem measureReal_not_isStrongExtractingMerger_ge (n d : ℕ) {ε : ℝ} (hε : ε < 1 / 2) :
    1 - (2 ^ n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (2 ^ d)) ^ (2 ^ n) ≤
      (uniformMergerMeasure n d).real {E | ¬ IsStrongExtractingMerger ε E} := by
  have inst_P := isProbabilityMeasure_uniformMergerMeasure n d
  exact (measureReal_forall_x_exists_y_forall_seed_ge n d).trans
    (MeasureTheory.measureReal_mono (subset_not_mergers_of_forall_x_exists_y hε).2)

end RandomMergerFailure

/-! ### Section 3.4: Seedless majority multimergers -/

section SeedlessMajorityMultimerger

/-- Seedless majority map on `t` bitstrings of length `n`, returning the majority of their first
bits (defaulting to `false` when `n = 0`). -/
@[expose, nolint defsWithUnderscore]
def seedlessMaj (n t : ℕ) (x : Fin t → Fin n → Bool) (_ : Fin 0 → Bool) : Fin 1 → Bool :=
  fun _ ↦ if hn : 0 < n then
    decide (t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card)
  else false

/-- Definitional unfolding of `seedlessMaj`. -/
theorem seedlessMaj_def (n t : ℕ) :
    seedlessMaj n t = fun x _ _ ↦ if hn : 0 < n then
      decide (t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card)
    else false := rfl

/-- Pointwise evaluation of `seedlessMaj`. -/
@[simp, grind =] theorem seedlessMaj_apply (n t : ℕ) (x : Fin t → Fin n → Bool)
    (j : Fin 0 → Bool) (k : Fin 1) :
    seedlessMaj n t x j k = if hn : 0 < n then
      decide (t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card)
    else false := rfl

private lemma centralBinom_sq_mul_le (k : ℕ) :
    (k.centralBinom) ^ 2 * (2 * k + 1) ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc := Nat.succ_mul_centralBinom_succ k
    have hcoef : 4 * (2 * k + 1) * (2 * k + 3) ≤ 16 * (k + 1) ^ 2 := by nlinarith
    have hmul : ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * (k + 1) + 1) ≤
        ((k + 1) * 4 ^ (k + 1)) ^ 2 := by
      calc ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * (k + 1) + 1)
          = 4 * (2 * k + 1) * (2 * k + 3) * (k.centralBinom ^ 2 * (2 * k + 1)) := by
            rw [hsucc, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]; ring
        _ ≤ 4 * (2 * k + 1) * (2 * k + 3) * (4 ^ k) ^ 2 := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (k + 1) ^ 2 * (4 ^ k) ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = ((k + 1) * 4 ^ (k + 1)) ^ 2 := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left
      (by linarith [show (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1)) =
          ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * (k + 1) + 1) by ring,
        show ((k + 1) * 4 ^ (k + 1)) ^ 2 = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 by ring] :
        (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1)) ≤
          (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2) (by positivity)

/-- **Central binomial square-root bound**:
`(k.centralBinom : ℝ) / 4 ^ k ≤ 1 / Real.sqrt (2 * k + 1)` for every `k : ℕ`. -/
theorem centralBinom_div_four_pow_le (k : ℕ) :
    (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k ≤ 1 / Real.sqrt (2 * (k : ℝ) + 1) := by
  have hc_pos : (0 : ℝ) < (k.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos k)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hreal : (k.centralBinom : ℝ) ^ 2 * (2 * (k : ℝ) + 1) ≤ ((4 : ℝ) ^ k) ^ 2 := by
    exact_mod_cast centralBinom_sq_mul_le k
  have hsqrt_le : Real.sqrt (2 * (k : ℝ) + 1) ≤ (4 : ℝ) ^ k / (k.centralBinom : ℝ) := by
    rw [Real.sqrt_le_iff, div_pow, le_div_iff₀ (pow_pos hc_pos 2)]
    exact ⟨div_nonneg h4_pos.le hc_pos.le, by linarith⟩
  rw [div_le_div_iff₀ h4_pos hsqrt_pos, one_mul]
  exact (mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le).trans_eq (mul_div_cancel₀ _ hc_pos.ne')

private def boolTrueCount {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ y j = true).card

private lemma boolTrueCount_le {m : ℕ} (y : Fin m → Bool) : boolTrueCount y ≤ m := by
  simpa [boolTrueCount] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _

private lemma card_filter_boolTrueCount_eq_choose (m r : ℕ) :
    (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y = r).card = m.choose r := by
  classical
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun y ↦ Finset.univ.filter fun j ↦ y j = true, invFun := fun s j ↦ decide (j ∈ s)
      left_inv := fun y ↦ funext fun j ↦ by simp, right_inv := fun s ↦ by ext j; simp }
  have himg : (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y = r).map e.toEmbedding =
      (Finset.univ : Finset (Fin m)).powersetCard r := by
    ext s; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hs ↦ ⟨e.symm s, by
      change (e (e.symm s)).card = r; simpa [e.apply_symm_apply] using hs, e.apply_symm_apply s⟩⟩
  rw [← Finset.card_map e.toEmbedding, himg, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_boolTrueCount_symm {m r : ℕ} (hrm : r ≤ m) :
    (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y < r).card =
      (Finset.univ.filter fun y : Fin m → Bool ↦ m - r < boolTrueCount y).card := by
  let neg : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun y j ↦ !y j, invFun := fun y j ↦ !y j
      left_inv := fun y ↦ funext fun j ↦ Bool.not_not (y j)
      right_inv := fun y ↦ funext fun j ↦ Bool.not_not (y j) }
  have hneg_count : ∀ y : Fin m → Bool, boolTrueCount (neg y) = m - boolTrueCount y := fun y ↦ by
    have hdisj : (Finset.univ.filter fun j : Fin m ↦ neg y j = true) =
        (Finset.univ.filter fun j : Fin m ↦ ¬ y j = true) := by ext j; simp [neg]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : Fin m ↦ y j = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change boolTrueCount y + (Finset.univ.filter fun j : Fin m ↦ ¬ y j = true).card = m at hsum
    rw [boolTrueCount, hdisj]; omega
  refine Finset.card_bij (fun y _ ↦ neg y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ neg.injective h)
    (fun z hz ↦ ⟨neg z, ?_, neg.apply_symm_apply z⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hle := boolTrueCount_le y; rw [hneg_count]; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hle := boolTrueCount_le z; change boolTrueCount (neg z) < r; rw [hneg_count]; omega

private lemma card_filter_lt_add_ge_eq_two_pow (m r : ℕ) :
    (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y < r).card +
      (Finset.univ.filter fun y : Fin m → Bool ↦ r ≤ boolTrueCount y).card = 2 ^ m ∧
    (Finset.univ.filter fun y : Fin m → Bool ↦ r ≤ boolTrueCount y).card =
      (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y = r).card +
        (Finset.univ.filter fun y : Fin m → Bool ↦ r < boolTrueCount y).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun y : Fin m → Bool ↦ boolTrueCount y < r)
  simp only [not_lt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h1
  have hdisj : Disjoint (Finset.univ.filter fun y : Fin m → Bool ↦ boolTrueCount y = r)
      (Finset.univ.filter fun y : Fin m → Bool ↦ r < boolTrueCount y) :=
    Finset.disjoint_filter.mpr fun _ _ ha hb ↦ by omega
  refine ⟨h1, ?_⟩; rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma card_filter_boolTrueCount_odd (k : ℕ) :
    (Finset.univ.filter fun y : Fin (2 * k) → Bool ↦ k < boolTrueCount y).card * 2 =
        4 ^ k - k.centralBinom ∧
      (Finset.univ.filter fun y : Fin (2 * k) → Bool ↦ k ≤ boolTrueCount y).card * 2 =
        4 ^ k + k.centralBinom := by
  obtain ⟨htot, hBC⟩ := card_filter_lt_add_ge_eq_two_pow (2 * k) k
  rw [pow_mul, show 2 ^ 2 = 4 by norm_num] at htot
  rw [card_filter_boolTrueCount_eq_choose, ← Nat.centralBinom_eq_two_mul_choose] at hBC
  have hsym := card_filter_boolTrueCount_symm (m := 2 * k) (r := k) (by omega)
  rw [show 2 * k - k = k by omega] at hsym; omega

private lemma two_mul_choose_odd_eq_centralBinom (m : ℕ) :
    2 * (2 * m + 1).choose (m + 1) = (m + 1).centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hsucc : (2 * (m + 1)).choose (m + 1) =
      (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; exact Nat.choose_succ_succ (2 * m + 1) m
  omega

private lemma card_filter_boolTrueCount_even (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦ k ≤ boolTrueCount y).card * 2 =
        2 ^ (2 * k - 1) ∧
      (Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦ k < boolTrueCount y).card * 2 =
        2 ^ (2 * k - 1) - k.centralBinom := by
  obtain ⟨htot, hBC⟩ := card_filter_lt_add_ge_eq_two_pow (2 * k - 1) k
  have hsym := card_filter_boolTrueCount_symm (m := 2 * k - 1) (r := k) (by omega)
  have heq : (Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦
      2 * k - 1 - k < boolTrueCount y) =
      (Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦ k ≤ boolTrueCount y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [heq] at hsym
  have hB : 2 * (Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦ boolTrueCount y = k).card =
      k.centralBinom := by
    rw [card_filter_boolTrueCount_eq_choose]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; exact two_mul_choose_odd_eq_centralBinom m
  omega

private lemma seedlessMaj_prob_bounds {n t : ℕ} (hn : 0 < n) (ht : 2 ≤ t)
    {X : PMF (Fin t → Fin n → Bool)} (hX : IsSWhereRandomSource t (t - 1) X) :
    let projCard := fun (P : ℕ → Prop) [DecidablePred P] ↦
      ((Finset.univ.filter fun y : Fin (t - 1) → Bool ↦ P (boolTrueCount y)).card : ℝ) /
        (2 : ℝ) ^ (t - 1)
    projCard (fun c ↦ t / 2 < c) ≤
        ((X.map fun x ↦ seedlessMaj n t x Fin.elim0) (fun _ ↦ true)).toReal ∧
      ((X.map fun x ↦ seedlessMaj n t x Fin.elim0) (fun _ ↦ true)).toReal ≤
        projCard (fun c ↦ t / 2 ≤ c) := by
  classical
  intro projCard; obtain ⟨_, ι, hι⟩ := hX
  let projBits : (Fin t → Fin n → Bool) → (Fin (t - 1) → Bool) := fun x j ↦ x (ι j) ⟨0, hn⟩
  have hproj_unif : X.map projBits = PMF.uniformFintype (Fin (t - 1) → Bool) := by
    rw [show projBits = (fun y : Fin (t - 1) → Fin n → Bool ↦ fun j ↦ y j ⟨0, hn⟩) ∘
        (fun x : Fin t → Fin n → Bool ↦ fun j ↦ x (ι j)) from rfl,
      ← PMF.map_comp, hι, map_uniformFintype_pi_comp (map_uniformFintype_pi_eval ⟨0, hn⟩)]
  have hcount_sandwich : ∀ x : Fin t → Fin n → Bool,
      boolTrueCount (projBits x) ≤
          (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card ∧
        (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card ≤
          boolTrueCount (projBits x) + 1 := fun x ↦ by
    let U : Finset (Fin t) := Finset.univ.image ι
    have hUcard : U.card = t - 1 := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    let S := Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true
    have hsplit := (Finset.card_sdiff_add_card_inter S U).symm.trans (Nat.add_comm _ _)
    have hSU : (S ∩ U).card = boolTrueCount (projBits x) :=
      (Finset.card_bij (fun j _ ↦ ι j)
        (fun j hj ↦ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        (fun _ _ _ _ h ↦ ι.injective h) (fun i hi ↦ by
          obtain ⟨hiS, hiU⟩ := Finset.mem_inter.mp hi
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hiU
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [projBits, hj] using (Finset.mem_filter.mp hiS).2⟩, hj⟩)).symm
    have hSdU : (S \ U).card ≤ 1 := by
      have hcard := Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (le_refl U))
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hUcard] at hcard; omega
    change boolTrueCount (projBits x) ≤ S.card ∧ S.card ≤ boolTrueCount (projBits x) + 1; omega
  have hmap_toReal : ∀ {β : Type} [DecidableEq β] (f : (Fin t → Fin n → Bool) → β) (b : β),
      ((X.map f) b).toReal = ∑ x : Fin t → Fin n → Bool, if f x = b then (X x).toReal else 0 :=
    fun f b ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
        (fun x _ ↦ by split_ifs <;> [exact X.apply_ne_top x; exact ENNReal.zero_ne_top])]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h : f x = b
        · rw [ite_eq_left h.symm, ite_eq_left h]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
  have hprob_eq : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ x : Fin t → Fin n → Bool,
          (if P (boolTrueCount (projBits x)) then (X x).toReal else 0) = projCard P := fun P _ ↦ by
    let F : Finset (Fin (t - 1) → Bool) := Finset.univ.filter fun y ↦ P (boolTrueCount y)
    rw [show projCard P = ∑ y ∈ F, ((X.map projBits) y).toReal by
      rw [hproj_unif]; simp [projCard, F, PMF.uniformFintype_apply, div_eq_mul_inv]]
    simp_rw [hmap_toReal projBits, Finset.sum_comm (s := F)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : projBits x ∈ F
    · rw [Finset.sum_eq_single (projBits x) (fun y _ hy ↦ ite_eq_right (Ne.symm hy))
        (fun hnot ↦ absurd hx hnot), ite_eq_left (Finset.mem_filter.mp hx).2, ite_eq_left rfl]
    · rw [ite_eq_right (fun hp ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))]
      exact (Finset.sum_eq_zero fun y hy ↦
        ite_eq_right fun heq : projBits x = y ↦ hx (heq ▸ hy)).symm
  have hX_true : ((X.map fun x ↦ seedlessMaj n t x Fin.elim0) (fun _ ↦ true)).toReal =
      ∑ x : Fin t → Fin n → Bool,
        if t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card
        then (X x).toReal else 0 := by
    rw [hmap_toReal]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (seedlessMaj n t x Fin.elim0 = fun _ : Fin 1 ↦ true) ↔
        t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card :=
      ⟨fun h ↦ by
        have h0 := congrFun h 0
        rwa [seedlessMaj_apply, dite_eq_left hn, decide_eq_true_eq] at h0,
       fun h ↦ funext fun _ ↦ by rw [seedlessMaj_apply, dite_eq_left hn, decide_eq_true h]⟩
    by_cases h : t / 2 < (Finset.univ.filter fun i : Fin t ↦ x i ⟨0, hn⟩ = true).card
    · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun he ↦ h (heq.mp he)), ite_eq_right h]
  rw [hX_true, ← hprob_eq (fun c ↦ t / 2 < c), ← hprob_eq (fun c ↦ t / 2 ≤ c)]
  refine ⟨Finset.sum_le_sum fun x _ ↦ ?_, Finset.sum_le_sum fun x _ ↦ ?_⟩
  · have h1 := (hcount_sandwich x).1
    split_ifs <;> [exact le_rfl; omega; exact ENNReal.toReal_nonneg; exact le_rfl]
  · have h2 := (hcount_sandwich x).2
    split_ifs <;> [exact le_rfl; omega; exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma centralBinom_le_pow_odd (k : ℕ) (hk : 1 ≤ k) : k.centralBinom ≤ 2 ^ (2 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [← two_mul_choose_odd_eq_centralBinom m, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hsum : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ j ∈ Finset.range (2 * m + 1 + 1), (2 * m + 1).choose j := by
    rw [← Finset.sum_pair (by omega : m ≠ m + 1)]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.singleton_subset_iff.mpr
        (Finset.mem_range.mpr (by omega))⟩)
  rw [Nat.sum_range_choose] at hsum; omega

private lemma ratio_eq_half_sub {a b c : ℕ} (hcb : c ≤ b) (hb : 0 < b) (h : a * 2 = b - c) :
    (a : ℝ) / (b : ℝ) = 1 / 2 - ((c : ℝ) / (b : ℝ)) / 2 := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hr : (a : ℝ) * 2 = (b : ℝ) - (c : ℝ) := by
    have hcast : ((a * 2 : ℕ) : ℝ) = ((b - c : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hcb] at hcast
  rw [div_eq_iff hb_pos.ne',
    show (1 / 2 - (c : ℝ) / (b : ℝ) / 2) * (b : ℝ) = ((b : ℝ) - (c : ℝ)) / 2 by
      field_simp [hb_pos.ne']]
  linarith

/-- **Seedless majority multimerger (`Odd t` sharp bound)**: for `1 ≤ n`, `2 ≤ t`, and `Odd t`,
`seedlessMaj n t` is a strong `(1 / (2 * Real.sqrt t), t - 1)`-extracting multimerger. -/
theorem isStrongExtractingMultimerger_seedlessMaj_odd {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (ht_odd : Odd t) :
    IsStrongExtractingMultimerger (1 / (2 * Real.sqrt t)) (t - 1) (seedlessMaj n t) := by
  rw [isStrongExtractingMultimerger_iff]; intro X hX
  have hε0 : 0 ≤ 1 / (2 * Real.sqrt t) := by positivity
  refine ⟨{Fin.elim0},
    by simp only [pow_zero, mul_one, Finset.card_singleton, Nat.cast_one]; linarith, fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.mp hj, statisticalDistance_fin_one_bool_eq_true]
  obtain ⟨hlow, hhigh⟩ := seedlessMaj_prob_bounds hn ht hX
  dsimp only at hlow hhigh; obtain ⟨k, rfl⟩ := ht_odd
  have ht_sub : 2 * k + 1 - 1 = 2 * k := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  obtain ⟨hC, hBC⟩ := card_filter_boolTrueCount_odd k
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
  have hc_le : k.centralBinom ≤ 4 ^ k := (centralBinom_le_pow_odd k (by omega)).trans
    ((Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 * k - 1 ≤ 2 * k)).trans_eq
      (by rw [pow_mul]; norm_num))
  have hlow_eq : ((Finset.univ.filter fun y : Fin (2 * k + 1 - 1) → Bool ↦
      (2 * k + 1) / 2 < boolTrueCount y).card : ℝ) / (2 : ℝ) ^ (2 * k + 1 - 1) =
      1 / 2 - ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) / 2 := by
    rw [ht_sub, hdiv, hpow2]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using ratio_eq_half_sub hc_le (by positivity) hC
  have hhigh_eq : ((Finset.univ.filter fun y : Fin (2 * k + 1 - 1) → Bool ↦
      (2 * k + 1) / 2 ≤ boolTrueCount y).card : ℝ) / (2 : ℝ) ^ (2 * k + 1 - 1) =
      1 / 2 + ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) / 2 := by
    rw [ht_sub, hdiv, hpow2, div_eq_iff h4k_pos.ne']
    have hBCr : ((Finset.univ.filter fun y : Fin (2 * k) → Bool ↦ k ≤ boolTrueCount y).card : ℝ) *
        2 = (4 : ℝ) ^ k + (k.centralBinom : ℝ) := by exact_mod_cast hBC
    rw [show (1 / 2 + (k.centralBinom : ℝ) / (4 : ℝ) ^ k / 2) * (4 : ℝ) ^ k =
      ((4 : ℝ) ^ k + (k.centralBinom : ℝ)) / 2 by field_simp [h4k_pos.ne']]; linarith
  rw [hlow_eq] at hlow; rw [hhigh_eq] at hhigh
  have hcb := centralBinom_div_four_pow_le k
  have hhalf : ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) / 2 ≤
      1 / (2 * Real.sqrt (2 * (k : ℝ) + 1)) :=
    (by linarith : ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) / 2 ≤
      (1 / Real.sqrt (2 * (k : ℝ) + 1)) / 2).trans_eq (by ring)
  rw [abs_le, show ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast; ring]
  exact ⟨by linarith, by linarith⟩

/-- **Seedless majority multimerger (`Odd t` weak bound)**: for `1 ≤ n`, `2 ≤ t`, and `Odd t`,
`seedlessMaj n t` is a weak `(1 / (2 * Real.sqrt t), t - 1)`-extracting multimerger. -/
theorem isWeakExtractingMultimerger_seedlessMaj_odd {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (ht_odd : Odd t) :
    IsWeakExtractingMultimerger (1 / (2 * Real.sqrt t)) (t - 1) (seedlessMaj n t) :=
  (isStrongExtractingMultimerger_seedlessMaj_odd hn ht
    ht_odd).isWeakExtractingMultimerger_of_seed_zero rfl

/-- **Seedless majority multimerger (strong)**: for `1 ≤ n` and `2 ≤ t`, `seedlessMaj n t` is a
strong `(1 / Real.sqrt t, t - 1)`-extracting multimerger. -/
theorem isStrongExtractingMultimerger_seedlessMaj {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    IsStrongExtractingMultimerger (1 / Real.sqrt t) (t - 1) (seedlessMaj n t) := by
  rcases Nat.even_or_odd t with ⟨k, hk_eq⟩ | ht_odd
  · rw [isStrongExtractingMultimerger_iff]; intro X hX
    have hε0 : 0 ≤ 1 / Real.sqrt t := by positivity
    refine ⟨{Fin.elim0},
      by simp only [pow_zero, mul_one, Finset.card_singleton, Nat.cast_one]; linarith,
      fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hj, statisticalDistance_fin_one_bool_eq_true]
    obtain ⟨hlow, hhigh⟩ := seedlessMaj_prob_bounds hn ht hX; dsimp only at hlow hhigh
    have hk : t = 2 * k := by omega
    subst hk; obtain ⟨hBC, hC⟩ := card_filter_boolTrueCount_even k (by omega)
    have hdiv : (2 * k) / 2 = k := by omega
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) := by positivity
    have hBC_eq : ((Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦
        (2 * k) / 2 ≤ boolTrueCount y).card : ℝ) / (2 : ℝ) ^ (2 * k - 1) = 1 / 2 := by
      rw [hdiv, div_eq_iff h2_pos.ne']
      have hBCr : ((Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦
          k ≤ boolTrueCount y).card : ℝ) * 2 = (2 : ℝ) ^ (2 * k - 1) := by exact_mod_cast hBC
      linarith
    have hC_eq : ((Finset.univ.filter fun y : Fin (2 * k - 1) → Bool ↦
        (2 * k) / 2 < boolTrueCount y).card : ℝ) / (2 : ℝ) ^ (2 * k - 1) =
        1 / 2 - (k.centralBinom : ℝ) / (4 : ℝ) ^ k := by
      rw [hdiv]
      have hr := ratio_eq_half_sub (centralBinom_le_pow_odd k (by omega)) (by positivity) hC
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hr; rw [hr]
      have h2_eq : 2 * (2 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k := by
        exact_mod_cast (by rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]; norm_num
          : 2 * 2 ^ (2 * k - 1) = 4 ^ k)
      rw [← h2_eq]; ring
    rw [hC_eq] at hlow; rw [hBC_eq] at hhigh
    have hcb := centralBinom_div_four_pow_le k
    have hinv_le : 1 / Real.sqrt (2 * (k : ℝ) + 1) ≤ 1 / Real.sqrt (2 * k : ℕ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact Real.sqrt_le_sqrt (by linarith))
    have hcb_pos : 0 ≤ (k.centralBinom : ℝ) / (4 : ℝ) ^ k := by positivity
    rw [abs_le]; constructor <;> linarith
  · have hodd := isStrongExtractingMultimerger_iff.mp
      (isStrongExtractingMultimerger_seedlessMaj_odd hn ht ht_odd)
    rw [isStrongExtractingMultimerger_iff]; intro X hX
    obtain ⟨S, hSc, hSd⟩ := hodd X hX
    have hsqrt_pos : (0 : ℝ) < Real.sqrt t :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t))
    have hle : 1 / (2 * Real.sqrt t) ≤ 1 / Real.sqrt t :=
      one_div_le_one_div_of_le hsqrt_pos (by linarith)
    refine ⟨S, (by simp only [pow_zero, mul_one]; linarith :
      (1 - 1 / Real.sqrt t) * (2 : ℝ) ^ 0 ≤ (1 - 1 / (2 * Real.sqrt t)) * (2 : ℝ) ^ 0).trans hSc,
      fun j hj ↦ (hSd j hj).trans hle⟩

/-- **Seedless majority multimerger (weak)**: for `1 ≤ n` and `2 ≤ t`, `seedlessMaj n t` is a
weak `(1 / Real.sqrt t, t - 1)`-extracting multimerger. -/
theorem isWeakExtractingMultimerger_seedlessMaj {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    IsWeakExtractingMultimerger (1 / Real.sqrt t) (t - 1) (seedlessMaj n t) :=
  (isStrongExtractingMultimerger_seedlessMaj hn ht).isWeakExtractingMultimerger_of_seed_zero rfl

end SeedlessMajorityMultimerger

/-! ### Concrete nontrivial witnesses -/

section Witnesses

private lemma logb_two_le_three_of_le_eight {x : ℝ} (hx0 : 0 < x) (hx8 : x ≤ 8) :
    Real.logb 2 x ≤ 3 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two hx0]
  linarith [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]

/-- Concrete nontrivial witness for `exists_isWeakExtractingMerger_upper` at `n = 5, t = 2,
m = 1, b = 5, ε = 1 / 2` with seed length `d ≤ 8`. -/
theorem exists_nontrivial_weakExtractingMerger_upper_witness :
    ∃ d : ℕ, (d : ℝ) ≤ 8 ∧ ∃ E : (Fin 2 → Fin 5 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsWeakExtractingMerger (1 / 2 : ℝ) E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isWeakExtractingMerger_upper (n := 5) (t := 2) (b := 5) (m := 1)
    (ε := 1 / 2) le_rfl le_rfl (by norm_num) (by norm_num)
    (by simp only [Nat.cast_one, Nat.cast_ofNat, one_div, inv_inv,
      Real.logb_self_eq_one one_lt_two]; norm_num)
  rw [show ((((2 - 1) * 5 : ℕ) : ℝ) + 1) = 6 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hd
  exact ⟨d, by linarith [logb_two_le_three_of_le_eight (x := 6) (by norm_num) (by norm_num)], E, hE⟩

/-- Concrete nontrivial witness for `exists_isStrongExtractingMerger_upper` at `n = 6, t = 2,
m = 1, b = 6, ε = 1 / 2` with seed length `d ≤ 10`. -/
theorem exists_nontrivial_strongExtractingMerger_upper_witness :
    ∃ d : ℕ, (d : ℝ) ≤ 10 ∧ ∃ E : (Fin 2 → Fin 6 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsStrongExtractingMerger (1 / 2 : ℝ) E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isStrongExtractingMerger_upper (n := 6) (t := 2) (b := 6)
    (m := 1) (ε := 1 / 2) le_rfl le_rfl (by norm_num) (by norm_num)
    (by simp only [Nat.cast_one, Nat.cast_ofNat, one_div, inv_inv,
      Real.logb_self_eq_one one_lt_two]; norm_num)
  rw [show ((((2 - 1) * 6 : ℕ) : ℝ) + 1) = 7 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hd
  exact ⟨d, by linarith [logb_two_le_three_of_le_eight (x := 7) (by norm_num) (by norm_num)], E, hE⟩

/-- Concrete nontrivial witness for `exists_isStrongExtractingMultimerger_upper` at `n = 3, t = 3,
s = 2, m = 1, b = 3, ε = 1 / 2` with seed length `d ≤ 9`. -/
theorem exists_nontrivial_strongExtractingMultimerger_upper_witness :
    ∃ d : ℕ, (d : ℝ) ≤ 9 ∧ ∃ E : (Fin 3 → Fin 3 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsStrongExtractingMultimerger (1 / 2 : ℝ) 2 E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isStrongExtractingMultimerger_upper (n := 3) (t := 3) (s := 2)
    (b := 3) (m := 1) (ε := 1 / 2) (by omega) (by omega) le_rfl (by norm_num) (by norm_num)
    (by simp only [Nat.cast_one, one_div, inv_inv, Real.logb_self_eq_one one_lt_two]; norm_num)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  rw [show ((((3 - 2) * 3 : ℕ) : ℝ) + 1) = 4 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two] at hd
  exact ⟨d, by linarith, E, hE⟩

/-- Concrete nontrivial quantitative witness that a random `E` fails to be an extracting merger at
`n = 4, d = 1, ε = 1 / 4` with probability greater than `4 / 5`. -/
theorem exists_nontrivial_random_merger_failure_witness :
    (4 / 5 : ℝ) < (uniformMergerMeasure 4 1).real
      {E | ¬ IsWeakExtractingMerger (1 / 4 : ℝ) E} ∧
    (4 / 5 : ℝ) < (uniformMergerMeasure 4 1).real
      {E | ¬ IsStrongExtractingMerger (1 / 4 : ℝ) E} := by
  have hnum : (4 / 5 : ℝ) < 1 - (2 ^ 4 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (2 ^ 1)) ^ (2 ^ 4) := by norm_num
  exact ⟨hnum.trans_le (measureReal_not_isWeakExtractingMerger_ge 4 1 (by norm_num)),
    hnum.trans_le (measureReal_not_isStrongExtractingMerger_ge 4 1 (by norm_num))⟩

/-- Concrete nontrivial witness for `seedlessMaj` at `n = 1, t = 3`: `seedlessMaj 1 3` is a
strong and weak `(1 / (2 * Real.sqrt 3), 2)`-extracting multimerger, and `(1 / Real.sqrt 3, 2)`
generally. -/
theorem exists_nontrivial_seedlessMaj_witness :
    IsStrongExtractingMultimerger (1 / (2 * Real.sqrt 3)) 2 (seedlessMaj 1 3) ∧
    IsWeakExtractingMultimerger (1 / (2 * Real.sqrt 3)) 2 (seedlessMaj 1 3) ∧
    IsStrongExtractingMultimerger (1 / Real.sqrt 3) 2 (seedlessMaj 1 3) := by
  have h1 := isStrongExtractingMultimerger_seedlessMaj_odd (n := 1) (t := 3) le_rfl (by omega)
    ⟨1, rfl⟩
  have h2 := isWeakExtractingMultimerger_seedlessMaj_odd (n := 1) (t := 3) le_rfl (by omega)
    ⟨1, rfl⟩
  have h3 := isStrongExtractingMultimerger_seedlessMaj (n := 1) (t := 3) le_rfl (by omega)
  rw [show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat] at h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- Concrete nontrivial witness for zero-entropy-loss weak extracting mergers
(`exists_isWeakExtractingMerger_of_le`) at `n = 1, t = 2, m = 1, ε = 1 / 4` (`d ≤ 8`), contrasting
directly with `not_exists_strongExtractingMerger_n_one_t_two`. -/
theorem exists_nontrivial_weakExtractingMerger_of_le_witness :
    ∃ d : ℕ, (d : ℝ) ≤ 8 ∧ ∃ E : (Fin 2 → Fin 1 → Bool) → (Fin d → Bool) → (Fin 1 → Bool),
      IsWeakExtractingMerger (1 / 4 : ℝ) E := by
  obtain ⟨d, hd, E, hE⟩ := exists_isWeakExtractingMerger_of_le (n := 1) (t := 2) (m := 1)
    (ε := 1 / 4) le_rfl le_rfl (by norm_num) (by norm_num)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  rw [show ((((2 - 1) * 1 : ℕ) : ℝ) + 1) = 2 by norm_num,
    show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num, Real.logb_self_eq_one one_lt_two, h4] at hd
  exact ⟨d, by linarith, E, hE⟩

end Witnesses

end Papers.arxiv_2306_16915

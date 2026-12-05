module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carol Xuan Long, Hsiang Hsu, Wael Alghamdi,
   Flavio P. Calmon, "Arbitrariness Lies Beyond the Fairness-Accuracy Frontier",
   arXiv:2306.09425 (v1), https://arxiv.org/abs/2306.09425. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2306_09425.Defs

/-!
# Orthogonality of Fairness and Arbitrariness

This module formalizes Section 3.1 (`Sections/Section3-Bounds.tex:4-34`) of Long, Hsu, Alghamdi, and
Calmon, *Arbitrariness Lies Beyond the Fairness-Accuracy Frontier* (`arXiv:2306.09425v1`).
(Example 2 on symmetric two-group Gaussian mixture threshold classifiers is formalized in
`Papers.arxiv_2306_09425.GaussianThresholds`.)

## Main declarations

- `example_oae_with_positive_ambiguity`, `example_unfair_with_zero_ambiguity`: Example 1
  (`Ambiguity ≠ OAE`, `Section3-Bounds.tex:8-14`, `fig::diagram`), exhibiting both fair
  (`SatisfiesEmpiricalOAE`) binary models with positive ambiguity `2 * ε` (up to `1`) and unfair
  models with zero ambiguity.
- `exists_rashomon_oae_maximal_ambiguity`, `exists_rashomon_floor_ambiguity`: Proposition 3.1
  (`\label{prop::worst case}`, `Section3-Bounds.tex:27-30`), constructing an empirical Rashomon
  set of `m ≥ 2` binary classifiers on any nonempty dataset with distinct feature vectors that
  satisfies `SatisfiesEmpiricalOAE` and attains maximal ambiguity `min 1 (m * ε)` (and the
  floor-count formula for arbitrary group sizes).
- `counterexample_prop_worst_case_m_eq_one`, `counterexample_prop_worst_case_nondivisible`:
  explicit counterexamples documenting the `m ≥ 2` and group-divisibility boundary conditions
  recorded in `README.md#formalization-notes`.
- `satisfiesEmpiricalOAE_iff_satisfiesOAE_uniform`,
  `exists_inEmpiricalRashomonSet_oae_maximal_ambiguity`: bridge theorems connecting empirical OAE
  to measure-theoretic `SatisfiesOAE` and packaging Proposition 3.1 into `InEmpiricalRashomonSet`.

## Source correspondence

- `Sections/Section3-Bounds.tex:8-14` (`\label{fig::diagram}`):
  `example_oae_with_positive_ambiguity`, `example_unfair_with_zero_ambiguity`
- `Sections/Section3-Bounds.tex:27-30` (`\label{prop::worst case}`):
  `exists_rashomon_oae_maximal_ambiguity`, `exists_rashomon_floor_ambiguity`,
  `exists_inEmpiricalRashomonSet_oae_maximal_ambiguity`

## Formalization notes

Proposition 3.1 requires `m ≥ 2` (for `m = 1`, ambiguity is `0` by definition whereas
`min 1 (1 * ε) = ε > 0`) and divisibility `n_g * ε ∈ ℕ` for exact error rate `ε` and exact
equality `α = min 1 (m * ε)`; see `counterexample_prop_worst_case_m_eq_one`,
`counterexample_prop_worst_case_nondivisible`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_09425

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal

section PropositionWorstCase

private def cyclicBlock {m : ℕ} (n_g e : ℕ) (j : Fin m) : Finset (Fin n_g) :=
  Finset.univ.filter fun u : Fin n_g ↦ ∃ t < e, u.1 = (j.1 * e + t) % n_g

private theorem cyclicBlock_card {m : ℕ} {n_g e : ℕ} (he : 2 * e ≤ n_g) (j : Fin m) :
    (cyclicBlock n_g e j).card = e := by
  have hbij : (Finset.univ : Finset (Fin e)).card = (cyclicBlock n_g e j).card := by
    refine Finset.card_bij
      (fun (t : Fin e) _ ↦
        (⟨(j.1 * e + t.1) % n_g, Nat.mod_lt _ (by have := t.2; omega)⟩ : Fin n_g))
      ?_ ?_ ?_
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t.1, t.2, rfl⟩⟩
    · intro t₁ _ t₂ _ h
      have ht₁ : t₁.1 < e := t₁.2
      have ht₂ : t₂.1 < e := t₂.2
      have hmod : j.1 * e + t₁.1 ≡ j.1 * e + t₂.1 [MOD n_g] := Fin.mk.inj h
      have hmod' : t₁.1 ≡ t₂.1 [MOD n_g] := Nat.ModEq.add_left_cancel' (j.1 * e) hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
      exact Fin.ext hmod'
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨t, ht, hval⟩
      exact ⟨⟨t, ht⟩, Finset.mem_univ _, Fin.ext hval.symm⟩
  simpa using hbij.symm

private theorem cyclicBlock_disjoint_zero_one {m : ℕ} (hm : 2 ≤ m) {n_g e : ℕ} (he : 2 * e ≤ n_g) :
    Disjoint (cyclicBlock n_g e (⟨0, by omega⟩ : Fin m))
      (cyclicBlock n_g e (⟨1, by omega⟩ : Fin m)) := by
  unfold cyclicBlock
  rw [Finset.disjoint_filter]
  intro u _ h0 h1
  rcases h0 with ⟨t₀, ht₀, hu0⟩
  rcases h1 with ⟨t₁, ht₁, hu1⟩
  simp only [zero_mul, zero_add, one_mul] at hu0 hu1
  have hlt0 : t₀ < n_g := by omega
  have hlt1 : e + t₁ < n_g := by omega
  rw [Nat.mod_eq_of_lt hlt0] at hu0
  rw [Nat.mod_eq_of_lt hlt1] at hu1
  omega

private theorem mem_biUnion_cyclicBlock_iff {m : ℕ} (n_g e : ℕ) (u : Fin n_g) :
    u ∈ Finset.univ.biUnion (cyclicBlock n_g e : Fin m → Finset (Fin n_g)) ↔
      ∃ r < m * e, u.1 = r % n_g := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cyclicBlock, Finset.mem_filter]
  constructor
  · rintro ⟨j, t, ht, hu⟩
    refine ⟨j.1 * e + t, ?_, hu⟩
    have hj : j.1 + 1 ≤ m := j.2
    calc
      j.1 * e + t < j.1 * e + e := by omega
      _ = (j.1 + 1) * e := by ring
      _ ≤ m * e := Nat.mul_le_mul_right e hj
  · rintro ⟨r, hr, hu⟩
    have he_pos : 0 < e := by
      by_contra h0
      simp only [not_lt, nonpos_iff_eq_zero] at h0
      subst h0
      simp at hr
    have hr' : r < e * m := by linarith [mul_comm m e]
    refine ⟨⟨r / e, Nat.div_lt_of_lt_mul hr'⟩, r % e, Nat.mod_lt r he_pos, ?_⟩
    dsimp only
    rw [hu, mul_comm (r / e) e, Nat.div_add_mod]

private theorem card_biUnion_cyclicBlock {m : ℕ} (n_g e : ℕ) :
    (Finset.univ.biUnion (cyclicBlock n_g e : Fin m → Finset (Fin n_g))).card =
      min n_g (m * e) := by
  have heq : (Finset.univ.biUnion (cyclicBlock n_g e : Fin m → Finset (Fin n_g))) =
      Finset.univ.filter fun u : Fin n_g ↦ ∃ r < m * e, u.1 = r % n_g := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_biUnion_cyclicBlock_iff (m := m) n_g e u
  rw [heq]
  by_cases hle : m * e ≤ n_g
  · rw [Nat.min_eq_right hle]
    have hbij : (Finset.univ.filter fun u : Fin n_g ↦ ∃ r < m * e, u.1 = r % n_g).card =
        (Finset.univ : Finset (Fin (m * e))).card := by
      refine Finset.card_bij
        (fun (u : Fin n_g) hi ↦ (⟨u.1, by
          rcases (Finset.mem_filter.mp hi).2 with ⟨r, hr, hu⟩
          rw [hu, Nat.mod_eq_of_lt (by omega)]
          exact hr⟩ : Fin (m * e)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨b.1, b.2, (Nat.mod_eq_of_lt (by omega)).symm⟩⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  · rw [Nat.min_eq_left (by omega)]
    have huniv : (Finset.univ.filter fun u : Fin n_g ↦ ∃ r < m * e, u.1 = r % n_g) =
        Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨u.1, by omega, (Nat.mod_eq_of_lt u.2).symm⟩
    rw [huniv, Finset.card_fin]

private noncomputable def groupEquiv {n K : ℕ} (s : Fin n → Fin K) (g : Fin K) :
    Fin (Finset.univ.filter fun i : Fin n ↦ s i = g).card ≃ {i : Fin n // s i = g} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])).symm

private noncomputable def inCyclicError {n m K : ℕ} (s : Fin n → Fin K) (e : Fin K → ℕ)
    (j : Fin m) (i : Fin n) : Bool :=
  decide ((groupEquiv s (s i)).symm ⟨i, rfl⟩ ∈
    cyclicBlock (Finset.univ.filter fun i' : Fin n ↦ s i' = s i).card (e (s i)) j)

private theorem groupEquiv_symm_mem_iff {n m K : ℕ} (s : Fin n → Fin K) (e : Fin K → ℕ)
    (j : Fin m) (g : Fin K) (i : Fin n) (hg : s i = g) :
    inCyclicError s e j i = true ↔
      (groupEquiv s g).symm ⟨i, hg⟩ ∈
        cyclicBlock (Finset.univ.filter fun i' : Fin n ↦ s i' = g).card (e g) j := by
  subst hg
  simp [inCyclicError]

private noncomputable def cyclicClassifier {X : Type*} {n m K : ℕ} (x : Fin n → X)
    (s : Fin n → Fin K) (y : Fin n → Bool) (e : Fin K → ℕ) (j : Fin m) (v : X) : ℝ := by
  classical
  exact if hv : ∃ i : Fin n, x i = v then
    let i := Classical.choose hv
    if inCyclicError s e j i then (if y i then 0 else 1) else (if y i then 1 else 0)
  else 0

private theorem cyclicClassifier_apply_sample {X : Type*} {n m K : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool) (e : Fin K → ℕ)
    (j : Fin m) (i : Fin n) :
    cyclicClassifier x s y e j (x i) =
      if inCyclicError s e j i then (if y i then 0 else 1) else (if y i then 1 else 0) := by
  unfold cyclicClassifier
  have hex : ∃ i' : Fin n, x i' = x i := ⟨i, rfl⟩
  have hcho : Classical.choose hex = i := hx (Classical.choose_spec hex)
  simp only [hex, ↓reduceDIte, hcho]

private theorem cyclicClassifier_err_iff {X : Type*} {n m K : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool) (e : Fin K → ℕ)
    (j : Fin m) (i : Fin n) :
    (thresholdPredict (cyclicClassifier x s y e j) (x i) ≠ y i) ↔
      inCyclicError s e j i = true := by
  rw [thresholdPredict_def, cyclicClassifier_apply_sample hx]
  cases y i <;> by_cases herr : inCyclicError s e j i = true <;> simp [herr] <;> norm_num

private theorem card_group_cyclicError {n m K : ℕ} (s : Fin n → Fin K) (e : Fin K → ℕ)
    (j : Fin m) (g : Fin K) :
    (Finset.univ.filter fun i : Fin n ↦ s i = g ∧ inCyclicError s e j i = true).card =
      (cyclicBlock (Finset.univ.filter fun i' : Fin n ↦ s i' = g).card (e g) j).card := by
  refine Finset.card_bij
    (fun i hi ↦ (groupEquiv s g).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hg, herr⟩
    exact (groupEquiv_symm_mem_iff s e j g i hg).mp herr
  · intro i₁ _ i₂ _ h
    exact Subtype.ext_iff.mp ((groupEquiv s g).symm.injective h)
  · intro u hu
    let sub := groupEquiv s g u
    refine ⟨sub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub.2, ?_⟩, ?_⟩
    · rw [groupEquiv_symm_mem_iff s e j g sub.1 sub.2]
      simpa [sub] using hu
    · simp [sub]

private theorem exists_per_group_error_classifiers {X : Type*} {n m K : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool) (hm : 2 ≤ m)
    (e : Fin K → ℕ)
    (he : ∀ g : Fin K, 2 * e g ≤ (Finset.univ.filter fun i : Fin n ↦ s i = g).card) :
    ∃ h : Fin m → X → ℝ,
      (∀ (j : Fin m) (v : X), h j v = 0 ∨ h j v = 1) ∧
      (∀ (j : Fin m) (g : Fin K),
        (Finset.univ.filter fun i : Fin n ↦
          s i = g ∧ thresholdPredict (h j) (x i) ≠ y i).card = e g) ∧
      (∀ j : Fin m, empiricalZeroOneError x y (h j) = (∑ g : Fin K, e g : ℝ) / n) ∧
      ambiguity x h =
        (∑ g : Fin K,
          min (Finset.univ.filter fun i : Fin n ↦ s i = g).card (m * e g) : ℝ) / n := by
  refine ⟨cyclicClassifier x s y e, ?_, ?_, ?_, ?_⟩
  · intro j v
    unfold cyclicClassifier
    by_cases hv : ∃ i : Fin n, x i = v
    · simp only [hv, ↓reduceDIte]
      by_cases h1 : inCyclicError s e j (Classical.choose hv) = true <;>
        by_cases h2 : y (Classical.choose hv) = true <;> simp [h1, h2]
    · simp [hv]
  · intro j g
    have hfilt : (Finset.univ.filter fun i : Fin n ↦
        s i = g ∧ thresholdPredict (cyclicClassifier x s y e j) (x i) ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ s i = g ∧ inCyclicError s e j i = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicClassifier_err_iff hx]
    rw [hfilt, card_group_cyclicError, cyclicBlock_card (he g)]
  · intro j
    rw [empiricalZeroOneError_eq_card_div]
    congr 1
    have hfib : (Finset.univ.filter fun i : Fin n ↦
        thresholdPredict (cyclicClassifier x s y e j) (x i) ≠ y i).card =
        ∑ g : Fin K, (Finset.univ.filter fun i : Fin n ↦
          s i = g ∧ inCyclicError s e j i = true).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          cyclicClassifier_err_iff hx]
        exact ⟨fun h ↦ ⟨s i, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · intro g₁ _ g₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [hfib]
    push_cast
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact_mod_cast (card_group_cyclicError s e j g).trans (cyclicBlock_card (he g) j)
  · rw [ambiguity_def]
    congr 1
    have hamb_iff : ∀ i : Fin n,
        (∃ j j' : Fin m,
          thresholdPredict (cyclicClassifier x s y e j) (x i) ≠
          thresholdPredict (cyclicClassifier x s y e j') (x i)) ↔
        (∃ j : Fin m, inCyclicError s e j i = true) := by
      intro i
      constructor
      · rintro ⟨j, j', hne⟩
        by_cases hj : inCyclicError s e j i = true
        · exact ⟨j, hj⟩
        · refine ⟨j', ?_⟩
          by_contra hj'
          have h1 : thresholdPredict (cyclicClassifier x s y e j) (x i) = y i := by
            by_contra hc
            exact hj ((cyclicClassifier_err_iff hx s y e j i).mp hc)
          have h2 : thresholdPredict (cyclicClassifier x s y e j') (x i) = y i := by
            by_contra hc
            exact hj' ((cyclicClassifier_err_iff hx s y e j' i).mp hc)
          exact hne (h1.trans h2.symm)
      · rintro ⟨j, hj⟩
        have hdisj := cyclicBlock_disjoint_zero_one hm (he (s i))
        let j₀ : Fin m := ⟨(0 : ℕ), by omega⟩
        let j₁ : Fin m := ⟨(1 : ℕ), by omega⟩
        by_cases hj₀ : inCyclicError s e j₀ i = true
        · refine ⟨j₀, j₁, ?_⟩
          have h0 : thresholdPredict (cyclicClassifier x s y e j₀) (x i) ≠ y i :=
            (cyclicClassifier_err_iff hx s y e j₀ i).mpr hj₀
          have h1 : thresholdPredict (cyclicClassifier x s y e j₁) (x i) = y i := by
            by_contra hc
            have hj₁ := (cyclicClassifier_err_iff hx s y e j₁ i).mp hc
            rw [inCyclicError, decide_eq_true_eq] at hj₀ hj₁
            exact Finset.disjoint_left.mp hdisj hj₀ hj₁
          cases y i <;> simp_all
        · refine ⟨j, j₀, ?_⟩
          have h0 : thresholdPredict (cyclicClassifier x s y e j) (x i) ≠ y i :=
            (cyclicClassifier_err_iff hx s y e j i).mpr hj
          have h1 : thresholdPredict (cyclicClassifier x s y e j₀) (x i) = y i := by
            by_contra hc
            exact hj₀ ((cyclicClassifier_err_iff hx s y e j₀ i).mp hc)
          cases y i <;> simp_all
    have hfib : (Finset.univ.filter fun i : Fin n ↦
        ∃ j j' : Fin m,
          thresholdPredict (cyclicClassifier x s y e j) (x i) ≠
          thresholdPredict (cyclicClassifier x s y e j') (x i)).card =
        ∑ g : Fin K, (Finset.univ.filter fun i : Fin n ↦
          s i = g ∧ ∃ j : Fin m, inCyclicError s e j i = true).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        rw [hamb_iff]
        exact ⟨fun h ↦ ⟨s i, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · intro g₁ _ g₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [hfib]
    have hnat : (∑ g : Fin K, (Finset.univ.filter fun i : Fin n ↦
        s i = g ∧ ∃ j : Fin m, inCyclicError s e j i = true).card) =
        ∑ g : Fin K, min (Finset.univ.filter fun i : Fin n ↦ s i = g).card (m * e g) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← card_biUnion_cyclicBlock (m := m)]
      refine Finset.card_bij
        (fun i hi ↦ (groupEquiv s g).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hg, j, hj⟩
        rw [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_univ j, (groupEquiv_symm_mem_iff s e j g i hg).mp hj⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext_iff.mp ((groupEquiv s g).symm.injective h)
      · intro u hu
        rw [Finset.mem_biUnion] at hu
        rcases hu with ⟨j, _, hu⟩
        let sub := groupEquiv s g u
        refine ⟨sub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub.2, j, ?_⟩, ?_⟩
        · rw [groupEquiv_symm_mem_iff s e j g sub.1 sub.2]
          simpa [sub] using hu
        · simp [sub]
    rw [hnat]
    push_cast
    rfl

private theorem sum_group_card {n K : ℕ} (s : Fin n → Fin K) :
    (∑ g : Fin K, (Finset.univ.filter fun i : Fin n ↦ s i = g).card) = n := by
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun g : Fin K ↦
        Finset.univ.filter fun i : Fin n ↦ s i = g) = Finset.univ := by
      ext i
      simp
    rw [huniv, Finset.card_fin]
  · intro g₁ _ g₂ _ hne
    exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- **Proposition 3.1 (`\label{prop::worst case}`, `Section3-Bounds.tex:27-30`)**: Given any
nonempty dataset `(x, s, y)` (`1 ≤ n`) with distinct feature vectors (`Function.Injective x`),
`ε ∈ [0, 1 / 2]`, `m ≥ 2` models, and group-level error counts `k_g = n_g * ε ∈ ℕ` for every
group `g : Fin K`, there exists an `m`-tuple `h : Fin m → X → ℝ` of `{0, 1}`-valued classifiers
in the unrestricted empirical Rashomon set (`empiricalZeroOneError` equal to `ε`) that satisfies
`SatisfiesEmpiricalOAE` and attains the upper-bound ambiguity `ambiguity x h = min 1 (m * ε)`. -/
theorem exists_rashomon_oae_maximal_ambiguity {X : Type*} {n m K : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool)
    (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hdiv : ∀ g : Fin K, ∃ k : ℕ,
      (k : ℝ) = ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε) :
    ∃ h : Fin m → X → ℝ,
      (∀ (j : Fin m) (v : X), h j v = 0 ∨ h j v = 1) ∧
      (∀ j : Fin m, empiricalZeroOneError x y (h j) = ε) ∧
      (∀ j : Fin m, SatisfiesEmpiricalOAE x s y (h j)) ∧
      ambiguity x h = min 1 (m * ε) := by
  choose e he_eq using hdiv
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he_bound : ∀ g : Fin K,
      2 * e g ≤ (Finset.univ.filter fun i : Fin n ↦ s i = g).card := by
    intro g
    have hreal : ((2 * e g : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) := by
      push_cast
      rw [he_eq g]
      have hng_nonneg : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [hε.2]
    exact_mod_cast hreal
  rcases exists_per_group_error_classifiers hx s y hm e he_bound with
    ⟨h, hbin, herr_g, herr_tot, hamb⟩
  refine ⟨h, hbin, ?_, ?_, ?_⟩
  · intro j
    rw [herr_tot j]
    have hsum : (∑ g : Fin K, (e g : ℝ)) = (n : ℝ) * ε := by
      simp_rw [he_eq]
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast sum_group_card s
    rw [hsum, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
  · intro j
    rw [satisfiesEmpiricalOAE_def]
    intro g g' ⟨i₀, hi₀⟩ ⟨i₀', hi₀'⟩
    have hacc : ∀ g₁ : Fin K, (∃ i : Fin n, s i = g₁) →
        groupAccuracy x s y (h j) g₁ = 1 - ε := by
      intro g₁ ⟨i₁, hi₁⟩
      rw [groupAccuracy_def]
      let n_g := (Finset.univ.filter fun i : Fin n ↦ s i = g₁).card
      have hng_pos : (0 : ℝ) < n_g := by
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₁, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      have hcompl : (Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card +
          (Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) ≠ y i).card = n_g := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2.2 h1.2
      rw [herr_g j g₁] at hcompl
      have hle : e g₁ ≤ n_g := by omega
      have hsub : ((Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card : ℝ) = (n_g : ℝ) - (e g₁ : ℝ) := by
        have : (Finset.univ.filter fun i : Fin n ↦
            s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card = n_g - e g₁ := by omega
        rw [this, Nat.cast_sub hle]
      change ((Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card : ℝ) / (n_g : ℝ) = 1 - ε
      rw [hsub, he_eq g₁]
      have hmul : (n_g : ℝ) - (n_g : ℝ) * ε = (n_g : ℝ) * (1 - ε) := by ring
      rw [hmul, mul_div_cancel_left₀ _ (ne_of_gt hng_pos)]
    rw [hacc g ⟨i₀, hi₀⟩, hacc g' ⟨i₀', hi₀'⟩]
  · rw [hamb]
    have hmin_eq : ∀ g : Fin K,
        ((min (Finset.univ.filter fun i : Fin n ↦ s i = g).card (m * e g) : ℕ) : ℝ) =
          ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * min 1 ((m : ℝ) * ε) := by
      intro g
      let n_g := (Finset.univ.filter fun i : Fin n ↦ s i = g).card
      by_cases hng0 : n_g = 0
      · have heg0 : e g = 0 := by
          have : (e g : ℝ) = 0 := by
            rw [he_eq g]
            have : ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) = 0 := by
              exact_mod_cast hng0
            rw [this, zero_mul]
          exact_mod_cast this
        change ((min n_g (m * e g) : ℕ) : ℝ) = (n_g : ℝ) * min 1 ((m : ℝ) * ε)
        rw [hng0, heg0]
        simp
      · have hng_pos : (0 : ℝ) < n_g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hng0)
        by_cases hcase : m * e g ≤ n_g
        · have hreal : (m : ℝ) * ε ≤ 1 := by
            have hme : ((m * e g : ℕ) : ℝ) ≤ (n_g : ℝ) := Nat.cast_le.mpr hcase
            push_cast at hme
            rw [he_eq g] at hme
            nlinarith
          change ((min n_g (m * e g) : ℕ) : ℝ) = (n_g : ℝ) * min 1 ((m : ℝ) * ε)
          rw [Nat.min_eq_right hcase, min_eq_right hreal]
          push_cast
          rw [he_eq g]
          ring
        · have hreal : 1 ≤ (m : ℝ) * ε := by
            have hme : (n_g : ℝ) ≤ ((m * e g : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hme
            rw [he_eq g] at hme
            nlinarith
          change ((min n_g (m * e g) : ℕ) : ℝ) = (n_g : ℝ) * min 1 ((m : ℝ) * ε)
          rw [Nat.min_eq_left (by omega), min_eq_left hreal, mul_one]
    have hmin_eq' : ∀ g : Fin K,
        min ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) ((m : ℝ) * (e g : ℝ)) =
          ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * min 1 ((m : ℝ) * ε) := by
      intro g
      have hg := hmin_eq g
      push_cast at hg
      exact hg
    rw [Finset.sum_congr rfl fun g _ ↦ hmin_eq' g, ← Finset.sum_mul]
    have hsum : (∑ g : Fin K, ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ)) = n := by
      exact_mod_cast sum_group_card s
    rw [hsum, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]

/-- General floor-count version of Proposition 3.1 (`Section3-Bounds.tex:27-30`) without
divisibility assumptions: for arbitrary group sizes `n_g`, assigning `⌊n_g * ε⌋₊` cyclic errors
in each group yields `{0, 1}`-valued classifiers with `empiricalZeroOneError ≤ ε` and ambiguity
`(∑ g, min n_g (m * ⌊n_g * ε⌋₊)) / n`, satisfying `SatisfiesEmpiricalOAE` whenever all nonempty
groups have equal size. -/
theorem exists_rashomon_floor_ambiguity {X : Type*} {n m K : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool)
    (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ h : Fin m → X → ℝ,
      (∀ (j : Fin m) (v : X), h j v = 0 ∨ h j v = 1) ∧
      (∀ j : Fin m, empiricalZeroOneError x y (h j) ≤ ε) ∧
      ambiguity x h =
        (∑ g : Fin K,
          min ((Finset.univ.filter fun i : Fin n ↦ s i = g).card)
            (m * ⌊((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε⌋₊) : ℝ) / n ∧
      ((∀ g g' : Fin K, (∃ i : Fin n, s i = g) → (∃ i : Fin n, s i = g') →
          (Finset.univ.filter fun i : Fin n ↦ s i = g).card =
            (Finset.univ.filter fun i : Fin n ↦ s i = g').card) →
        ∀ j : Fin m, SatisfiesEmpiricalOAE x s y (h j)) := by
  let e : Fin K → ℕ := fun g ↦
    ⌊((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε⌋₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he_le_real : ∀ g : Fin K,
      (e g : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε := by
    intro g
    have hnonneg : 0 ≤ ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε :=
      mul_nonneg (Nat.cast_nonneg _) hε.1
    exact Nat.floor_le hnonneg
  have he_bound : ∀ g : Fin K,
      2 * e g ≤ (Finset.univ.filter fun i : Fin n ↦ s i = g).card := by
    intro g
    have hreal : ((2 * e g : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) := by
      push_cast
      have hng_nonneg : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [he_le_real g, hε.2]
    exact_mod_cast hreal
  rcases exists_per_group_error_classifiers hx s y hm e he_bound with
    ⟨h, hbin, herr_g, herr_tot, hamb⟩
  refine ⟨h, hbin, ?_, hamb, ?_⟩
  · intro j
    rw [herr_tot j, div_le_iff₀ hn_pos]
    calc
      (∑ g : Fin K, (e g : ℝ)) ≤
          ∑ g : Fin K, ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε :=
        Finset.sum_le_sum fun g _ ↦ he_le_real g
      _ = (∑ g : Fin K, ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ)) * ε := by
        rw [Finset.sum_mul]
      _ = ε * n := by
        have hsum : (∑ g : Fin K, ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ)) = n := by
          exact_mod_cast sum_group_card s
        rw [hsum, mul_comm]
  · intro heq_size j
    rw [satisfiesEmpiricalOAE_def]
    intro g g' hg hg'
    have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ s i = g).card =
        (Finset.univ.filter fun i : Fin n ↦ s i = g').card := heq_size g g' hg hg'
    have heg_eq : e g = e g' := by
      simp only [e, hcard_eq]
    rw [groupAccuracy_def, groupAccuracy_def]
    have hcompl : ∀ g₁ : Fin K, (Finset.univ.filter fun i : Fin n ↦
        s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card =
        (Finset.univ.filter fun i : Fin n ↦ s i = g₁).card - e g₁ := by
      intro g₁
      have hsum : (Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) = y i).card +
          (Finset.univ.filter fun i : Fin n ↦
          s i = g₁ ∧ thresholdPredict (h j) (x i) ≠ y i).card =
          (Finset.univ.filter fun i : Fin n ↦ s i = g₁).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2.2 h1.2
      rw [herr_g j g₁] at hsum
      omega
    rw [hcompl g, hcompl g', hcard_eq, heg_eq]

/-- **Boundary-condition counterexample (`m = 1` boundary for Proposition 3.1,
`README.md#formalization-notes`)**: When `m = 1`,
`ambiguity x h = 0` for every single-model tuple `h : Fin 1 → X → ℝ`, whereas
`min 1 (1 * (1 / 4)) = 1 / 4 ≠ 0`. -/
theorem counterexample_prop_worst_case_m_eq_one :
    let x : Fin 4 → Fin 4 := id
    ∀ h : Fin 1 → Fin 4 → ℝ,
      ambiguity x h = 0 ∧ ambiguity x h ≠ min (1 : ℝ) ((1 : ℕ) * (1 / 4 : ℝ)) := by
  intro x h
  have hzero : ambiguity x h = 0 := ambiguity_eq_zero_of_le_one le_rfl x h
  refine ⟨hzero, ?_⟩
  rw [hzero]
  norm_num

/-- **Boundary-condition counterexample (non-divisibility boundary for Proposition 3.1,
`README.md#formalization-notes`)**: For
`m = 2`, `n = 3`, `K = 1`, and `ε = 1 / 4` (`n * ε = 3 / 4 ∉ ℕ`), any two models with
`empiricalZeroOneError ≤ 1 / 4` make `0` errors on all `3` samples, forcing `ambiguity x h = 0`
rather than `min 1 (2 * (1 / 4)) = 1 / 2`. -/
theorem counterexample_prop_worst_case_nondivisible :
    let x : Fin 3 → Fin 3 := id
    let y : Fin 3 → Bool := fun _ ↦ true
    ∀ h : Fin 2 → Fin 3 → ℝ,
      (∀ j : Fin 2, empiricalZeroOneError x y (h j) ≤ 1 / 4) →
      ambiguity x h = 0 ∧ ambiguity x h ≠ min (1 : ℝ) ((2 : ℕ) * (1 / 4 : ℝ)) := by
  intro x y h herr
  have hzero_err : ∀ (j : Fin 2) (i : Fin 3), thresholdPredict (h j) (x i) = true := by
    intro j i
    have hj := herr j
    rw [empiricalZeroOneError_eq_card_div] at hj
    have hcard_lt : (Finset.univ.filter fun i' : Fin 3 ↦
        thresholdPredict (h j) (x i') ≠ y i').card < 1 := by
      have hreal : ((Finset.univ.filter fun i' : Fin 3 ↦
          thresholdPredict (h j) (x i') ≠ y i').card : ℝ) < 1 := by
        push_cast at hj
        linarith
      exact_mod_cast hreal
    have hempty : (Finset.univ.filter fun i' : Fin 3 ↦
        thresholdPredict (h j) (x i') ≠ y i') = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    by_contra hfalse
    have hmem : i ∈ Finset.univ.filter fun i' : Fin 3 ↦
        thresholdPredict (h j) (x i') ≠ y i' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [y, hfalse]
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  have hamb0 : ambiguity x h = 0 := by
    rw [ambiguity_def]
    have hempty : (Finset.univ.filter fun i : Fin 3 ↦
        ∃ j j' : Fin 2, thresholdPredict (h j) (x i) ≠ thresholdPredict (h j') (x i)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro j j' hne
      exact hne ((hzero_err j i).trans (hzero_err j' i).symm)
    rw [hempty]
    simp
  refine ⟨hamb0, ?_⟩
  rw [hamb0]
  norm_num

end PropositionWorstCase

section ExampleOne

private theorem ex1_group_card {k : ℕ} (hk : 1 ≤ k) (g : Fin 2) :
    (Finset.univ.filter fun i : Fin (4 * k) ↦
      (⟨i.1 / (2 * k), Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = g).card = 2 * k := by
  have h2k : 0 < 2 * k := by omega
  rcases g with ⟨_ | _ | _, hg⟩
  · have hset : (Finset.univ.filter fun i : Fin (4 * k) ↦
        (⟨i.1 / (2 * k), Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = ⟨0, hg⟩) =
        Finset.univ.filter fun i : Fin (4 * k) ↦ i.1 < 2 * k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      exact ⟨fun h ↦ (Nat.div_eq_zero_iff_lt h2k).mp h, fun h ↦ Nat.div_eq_of_lt h⟩
    rw [hset]
    have hbij : (Finset.univ.filter fun i : Fin (4 * k) ↦ i.1 < 2 * k).card =
        (Finset.univ : Finset (Fin (2 * k))).card := by
      refine Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (2 * k)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  · have hset : (Finset.univ.filter fun i : Fin (4 * k) ↦
        (⟨i.1 / (2 * k), Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = ⟨1, hg⟩) =
        Finset.univ.filter fun i : Fin (4 * k) ↦ 2 * k ≤ i.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      rw [Nat.div_eq_iff h2k]
      omega
    rw [hset]
    have hbij : (Finset.univ.filter fun i : Fin (4 * k) ↦ 2 * k ≤ i.1).card =
        (Finset.univ : Finset (Fin (2 * k))).card := by
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1 - 2 * k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (2 * k)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := (Finset.mem_filter.mp hi₁).2
          have := (Finset.mem_filter.mp hi₂).2
          have := Fin.mk.inj h
          exact Fin.ext (by omega))
        (fun b _ ↦ ⟨⟨2 * k + b.1, by have := b.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    rw [hbij, Finset.card_fin]
  · omega

/-- **Example 1 (`Ambiguity ≠ OAE`, top-left panel of `fig::diagram`, `Section3-Bounds.tex:8-12`)**:
On a balanced two-group dataset of size `4 * k` (`2 * k` samples per group, `1 ≤ k`), for any error
rate `ε = r / (2 * k)` (`1 ≤ r ≤ k`), there exist two `{0, 1}`-valued classifiers `h₀, h₁` that
both satisfy `SatisfiesEmpiricalOAE` and have empirical 0-1 error `ε`, while achieving ambiguity
`2 * ε` (`1` when `r = k` and `ε = 1 / 2`). -/
theorem example_oae_with_positive_ambiguity {k r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let x : Fin (4 * k) → Fin (4 * k) := id
    let s : Fin (4 * k) → Fin 2 := fun i ↦ ⟨i.1 / (2 * k), Nat.div_lt_of_lt_mul (by omega)⟩
    let y : Fin (4 * k) → Bool := fun i ↦ decide (i.1 % (2 * k) < k)
    let ε : ℝ := (r : ℝ) / (2 * k)
    ∃ h₀ h₁ : Fin (4 * k) → ℝ,
      (∀ i, h₀ (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, h₁ (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
      empiricalZeroOneError x y h₀ ≤ ε ∧
      empiricalZeroOneError x y h₁ ≤ ε ∧
      SatisfiesEmpiricalOAE x s y h₀ ∧
      SatisfiesEmpiricalOAE x s y h₁ ∧
      ambiguity x ![h₀, h₁] = 2 * ε := by
  intro x s y ε
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hrk' : (r : ℝ) ≤ k := Nat.cast_le.mpr hrk
    linarith
  have hdiv : ∀ g : Fin 2, ∃ c : ℕ,
      (c : ℝ) = ((Finset.univ.filter fun i : Fin (4 * k) ↦ s i = g).card : ℝ) * ε := by
    intro g
    refine ⟨r, ?_⟩
    rw [ex1_group_card hk g]
    push_cast
    dsimp only [ε]
    field_simp
  rcases exists_rashomon_oae_maximal_ambiguity (by omega : 1 ≤ 4 * k) x Function.injective_id
    s y le_rfl hε hdiv with ⟨h, hbin, herr, hoae, hamb⟩
  refine ⟨h 0, h 1, ?_, ?_, le_of_eq (herr 0), le_of_eq (herr 1), hoae 0, hoae 1, ?_⟩
  · intro i
    rcases hbin 0 (x i) with hval | hval <;> simp [hval]
  · intro i
    rcases hbin 1 (x i) with hval | hval <;> simp [hval]
  · have heq : (![h 0, h 1] : Fin 2 → Fin (4 * k) → ℝ) = h := by
      ext j v
      fin_cases j <;> rfl
    have hle : ((2 : ℕ) : ℝ) * ε ≤ 1 := by
      push_cast
      linarith [hε.2]
    rw [heq, hamb, min_eq_right hle]
    push_cast
    rfl

/-- **Example 1 (`Ambiguity ≠ OAE`, lower-right panel of `fig::diagram`,
`Section3-Bounds.tex:13-14`)**: Two binary classifiers with identical error regions that err on
group `0` (`50%` accuracy) while predicting group `1` perfectly (`100%` accuracy) violate
`SatisfiesEmpiricalOAE` while attaining `ambiguity = 0`. -/
theorem example_unfair_with_zero_ambiguity :
    let x : Fin 4 → Fin 4 := id
    let s : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let y : Fin 4 → Bool := fun _ ↦ true
    ∃ h₀ h₁ : Fin 4 → ℝ,
      (∀ i, h₀ (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, h₁ (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ SatisfiesEmpiricalOAE x s y h₀ ∧
      ¬ SatisfiesEmpiricalOAE x s y h₁ ∧
      ambiguity x ![h₀, h₁] = 0 := by
  intro x s y
  let h : Fin 4 → ℝ := fun v ↦ if v = 0 then 0 else 1
  have hIcc : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp only [x, id_eq, h]
    split_ifs <;> norm_num
  have hpred : ∀ i : Fin 4, thresholdPredict h (x i) = decide (i ≠ 0) := by
    intro i
    fin_cases i <;> simp [x, h, thresholdPredict_def] <;> norm_num
  have hunfair : ¬ SatisfiesEmpiricalOAE x s y h := by
    rw [satisfiesEmpiricalOAE_def]
    intro hall
    have h01 := hall 0 1 ⟨0, rfl⟩ ⟨2, rfl⟩
    rw [groupAccuracy_def, groupAccuracy_def] at h01
    simp_rw [hpred] at h01
    have hc0 : (Finset.univ.filter fun i : Fin 4 ↦ s i = 0).card = 2 := by decide
    have hc1 : (Finset.univ.filter fun i : Fin 4 ↦ s i = 1).card = 2 := by decide
    have ha0 : (Finset.univ.filter fun i : Fin 4 ↦
        s i = 0 ∧ decide (i ≠ 0) = y i).card = 1 := by decide
    have ha1 : (Finset.univ.filter fun i : Fin 4 ↦
        s i = 1 ∧ decide (i ≠ 0) = y i).card = 2 := by decide
    rw [hc0, hc1, ha0, ha1] at h01
    norm_num at h01
  refine ⟨h, h, hIcc, hIcc, hunfair, hunfair, ?_⟩
  rw [ambiguity_def]
  have hempty : (Finset.univ.filter fun i : Fin 4 ↦
      ∃ j j' : Fin 2, thresholdPredict (![h, h] j) (x i) ≠ thresholdPredict (![h, h] j') (x i)) =
      ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_exists]
    intro j j' hne
    fin_cases j <;> fin_cases j' <;> simp at hne
  rw [hempty]
  simp

end ExampleOne

section DefinitionBridges

private lemma uniformOfFinset_univ_preimage {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).real {i : Fin n | p i} =
      ((Finset.univ.filter p).card : ℝ) / n := by
  classical
  rw [Measure.real, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fin]
  congr 3
  ext i
  simp

/-- Bridge between empirical Overall Accuracy Equality on `Fin n` and measure-theoretic
`SatisfiesOAE` under the uniform empirical measure `Measure.uniformOfFinset Finset.univ`. -/
theorem satisfiesEmpiricalOAE_iff_satisfiesOAE_uniform {X α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → X) (s : Fin n → α) (y : Fin n → Bool) (h : X → ℝ) :
    SatisfiesEmpiricalOAE x s y h ↔
      SatisfiesOAE (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) s y
        (fun i ↦ thresholdPredict h (x i)) := by
  classical
  let P : Measure (Fin n) := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    exact ENNReal.div_self hn_ne (ENNReal.natCast_ne_top n)
  have hcond_eq : ∀ g : α, (∃ i : Fin n, s i = g) →
      (P[| {i : Fin n | s i = g}]).real {i : Fin n | thresholdPredict h (x i) = y i} =
        groupAccuracy x s y h g := by
    intro g ⟨i₀, hi₀⟩
    have hcard_g_pos : 0 < (Finset.univ.filter fun i : Fin n ↦ s i = g).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hP_g : P {i : Fin n | s i = g} ≠ 0 := by
      intro hz
      have hz_real : P.real {i : Fin n | s i = g} = 0 := by simp [Measure.real, hz]
      rw [uniformOfFinset_univ_preimage (fun i : Fin n ↦ s i = g)] at hz_real
      have hpos : (0 : ℝ) < ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) / n :=
        div_pos (Nat.cast_pos.mpr hcard_g_pos) (Nat.cast_pos.mpr (by omega))
      linarith
    have hmeas_g : MeasurableSet {i : Fin n | s i = g} := .of_discrete
    have hcond_mul := ProbabilityTheory.cond_mul_eq_inter (μ := P) hmeas_g
      {i : Fin n | thresholdPredict h (x i) = y i}
    have hcond_real :
        (P[| {i : Fin n | s i = g}]).real {i : Fin n | thresholdPredict h (x i) = y i} *
          P.real {i : Fin n | s i = g} =
          P.real ({i : Fin n | s i = g} ∩ {i : Fin n | thresholdPredict h (x i) = y i}) := by
      have hto := congrArg ENNReal.toReal hcond_mul
      simpa [Measure.real, ENNReal.toReal_mul] using hto
    have hP_real_pos : 0 < P.real {i : Fin n | s i = g} := by
      rw [uniformOfFinset_univ_preimage (fun i : Fin n ↦ s i = g)]
      exact div_pos (Nat.cast_pos.mpr hcard_g_pos) (Nat.cast_pos.mpr (by omega))
    have hinter_eq :
        P.real ({i : Fin n | s i = g} ∩ {i : Fin n | thresholdPredict h (x i) = y i}) =
          ((Finset.univ.filter fun i : Fin n ↦ s i = g ∧ thresholdPredict h (x i) = y i).card : ℝ) /
            n := by
      simpa [Set.inter_def] using uniformOfFinset_univ_preimage
        (fun i : Fin n ↦ s i = g ∧ thresholdPredict h (x i) = y i)
    have hcond_div :
        (P[| {i : Fin n | s i = g}]).real {i : Fin n | thresholdPredict h (x i) = y i} =
          P.real ({i : Fin n | s i = g} ∩ {i : Fin n | thresholdPredict h (x i) = y i}) /
            P.real {i : Fin n | s i = g} :=
      (eq_div_iff (ne_of_gt hP_real_pos)).mpr hcond_real
    rw [hcond_div, hinter_eq, groupAccuracy_def,
      uniformOfFinset_univ_preimage (fun i : Fin n ↦ s i = g)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcg_ne : ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr hcard_g_pos)
    field_simp [hn_ne, hcg_ne]
  have hP_ne_iff : ∀ g : α, P {i : Fin n | s i = g} ≠ 0 ↔ ∃ i : Fin n, s i = g := by
    intro g
    constructor
    · intro hne
      by_contra hex
      push Not at hex
      have hset : {i : Fin n | s i = g} = ∅ := by
        ext i
        simp [hex i]
      exact hne (by simp [hset])
    · intro ⟨i₀, hi₀⟩ hz
      have hcard_g_pos : 0 < (Finset.univ.filter fun i : Fin n ↦ s i = g).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      have hz_real : P.real {i : Fin n | s i = g} = 0 := by simp [Measure.real, hz]
      rw [uniformOfFinset_univ_preimage (fun i : Fin n ↦ s i = g)] at hz_real
      have hpos : (0 : ℝ) < ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) / n :=
        div_pos (Nat.cast_pos.mpr hcard_g_pos) (Nat.cast_pos.mpr (by omega))
      linarith
  rw [satisfiesEmpiricalOAE_def, satisfiesOAE_def]
  constructor
  · intro hEmp g g' hg hg'
    rw [hcond_eq g ((hP_ne_iff g).mp hg), hcond_eq g' ((hP_ne_iff g').mp hg')]
    exact hEmp g g' ((hP_ne_iff g).mp hg) ((hP_ne_iff g').mp hg')
  · intro hOAE g g' hg hg'
    rw [← hcond_eq g hg, ← hcond_eq g' hg']
    exact hOAE g g' ((hP_ne_iff g).mpr hg) ((hP_ne_iff g').mpr hg')

/-- Proposition 3.1 directly produces an element of the unrestricted `InEmpiricalRashomonSet`
satisfying both `SatisfiesEmpiricalOAE` and `ambiguity x h = min 1 (m * ε)`. -/
theorem exists_inEmpiricalRashomonSet_oae_maximal_ambiguity {X : Type*} {n m K : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (hx : Function.Injective x) (s : Fin n → Fin K) (y : Fin n → Bool)
    (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hdiv : ∀ g : Fin K, ∃ k : ℕ,
      (k : ℝ) = ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) * ε) :
    ∃ h : Fin m → X → ℝ,
      InEmpiricalRashomonSet Set.univ x y
        (fun score label ↦ zeroOneLoss (decide (1 / 2 ≤ score)) label) ε h ∧
      (∀ j : Fin m, SatisfiesEmpiricalOAE x s y (h j)) ∧
      ambiguity x h = min 1 (m * ε) := by
  rcases exists_rashomon_oae_maximal_ambiguity hn x hx s y hm hε hdiv with
    ⟨h, hbin, herr, hoae, hamb⟩
  refine ⟨h, ?_, hoae, hamb⟩
  rw [inEmpiricalRashomonSet_def]
  refine ⟨fun _ ↦ Set.mem_univ _, fun j i ↦ ?_, fun j ↦ ?_⟩
  · rcases hbin j (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [← empiricalZeroOneError_eq_empiricalLoss]
    exact (herr j).le

end DefinitionBridges

end Papers.arxiv_2306_09425

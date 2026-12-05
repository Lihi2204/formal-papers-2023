module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.ExtremalConstructions
public import Papers.arxiv_2305_03163.HomogeneousClassification

/-!
# Sharp Upper Bounds and Small-Order Table for $1$-Homogeneous Spaces

Formalizes the remaining upper bounds and summary table from Section 6 of Christian Bargetz, Adam
Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1715–1816) under standard Lean axioms.

## Main declarations

- `distCard_le_of_two_mul_prime`, `deltaHom_one_eq_alphaBound_of_two_mul_prime`: upper bound
  $\delta(X) \le 3k + 2$ and exact identity $\Delta_1(2(2k+1)) = \alpha_{2(2k+1)}$ when $2k + 1$
  is prime.
- `IsBooleanMetricSpace.exists_card_eq_two_pow`, `distCard_le_card_sub_two`,
  `deltaHom_one_le_sub_two`: $2^m$ cardinality of finite Boolean spaces and the general bound
  $\Delta_1(n) \le n - 2$ for every non-power-of-two $n \ge 7$.
- `delta_chain_of_pos`, `deltaHom_one_eq_of_two_pow_or_odd`, `section_summary_bullets`,
  `table_deltaHom_two_and_one`: the four summary inequalities/identities and exact values/bounds of
  $\Delta_2(n)$ and $\Delta_1(n)$ for $1 \le n \le 20$ (Table 1).

## Source correspondence

- `\label{2timesPrime}` (`main.tex` lines 1715–1747): `distCard_le_of_two_mul_prime`,
  `deltaHom_one_eq_alphaBound_of_two_mul_prime`.
- Non-power-of-two upper bound (`main.tex` lines 1750–1775): `distCard_le_card_sub_two`,
  `deltaHom_one_le_sub_two`.
- Summary bullets and Table 1 (`main.tex` lines 1777–1816): `delta_chain_of_pos`,
  `deltaHom_one_eq_of_two_pow_or_odd`, `section_summary_bullets`, `table_deltaHom_two_and_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Prime-double upper bound: $\Delta_1(2p) = 3k + 2$ for $p = 2k + 1$ prime -/

section TwoTimesPrime

private noncomputable def altChain {X : Type*} (f₁ f₂ : X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => if Even n then f₁ (altChain f₁ f₂ x₀ n) else f₂ (altChain f₁ f₂ x₀ n)

private lemma altChain_succ_even {X : Type*} (f₁ f₂ : X → X) (x₀ : X) {n : ℕ} (hn : Even n) :
    altChain f₁ f₂ x₀ (n + 1) = f₁ (altChain f₁ f₂ x₀ n) := by
  simp [altChain, hn]

private lemma altChain_succ_odd {X : Type*} (f₁ f₂ : X → X) (x₀ : X) {n : ℕ} (hn : ¬ Even n) :
    altChain f₁ f₂ x₀ (n + 1) = f₂ (altChain f₁ f₂ x₀ n) := by
  simp [altChain, hn]

private lemma altChain_aut_comm {X : Type*} [MetricSpace X] (f₁ f₂ : X → X)
    (hf₁ : ∀ (g : X ≃ᵢ X) (x : X), g (f₁ x) = f₁ (g x))
    (hf₂ : ∀ (g : X ≃ᵢ X) (x : X), g (f₂ x) = f₂ (g x))
    (g : X ≃ᵢ X) (x₀ : X) (n : ℕ) :
    g (altChain f₁ f₂ x₀ n) = altChain f₁ f₂ (g x₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : Even n
    · rw [altChain_succ_even f₁ f₂ x₀ hn, hf₁, ih, altChain_succ_even f₁ f₂ (g x₀) hn]
    · rw [altChain_succ_odd f₁ f₂ x₀ hn, hf₂, ih, altChain_succ_odd f₁ f₂ (g x₀) hn]

private lemma altChain_even_shift {X : Type*} (f₁ f₂ : X → X) (x₀ : X) (i : ℕ) (hi : Even i) :
    ∀ j : ℕ, altChain f₁ f₂ (altChain f₁ f₂ x₀ i) j = altChain f₁ f₂ x₀ (i + j) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hij : Even (i + j) ↔ Even j := by
      rw [Nat.even_add]; simp [hi]
    by_cases hj : Even j
    · rw [altChain_succ_even f₁ f₂ _ hj, ih, ← Nat.add_assoc,
        altChain_succ_even f₁ f₂ x₀ (hij.mpr hj)]
    · rw [altChain_succ_odd f₁ f₂ _ hj, ih, ← Nat.add_assoc,
        altChain_succ_odd f₁ f₂ x₀ (fun h ↦ hj (hij.mp h))]

private lemma altChain_period {X : Type*} (f₁ f₂ : X → X) (x₀ : X) {m : ℕ} (hm : Even m)
    (hper : altChain f₁ f₂ x₀ m = x₀) :
    ∀ n : ℕ, altChain f₁ f₂ x₀ (n + m) = altChain f₁ f₂ x₀ n := by
  intro n
  induction n with
  | zero => rw [zero_add]; exact hper
  | succ n ih =>
    have hnm : Even (n + m) ↔ Even n := by
      rw [Nat.even_add]; simp [hm]
    by_cases hn : Even n
    · rw [Nat.succ_add, altChain_succ_even f₁ f₂ x₀ (hnm.mpr hn), ih,
        altChain_succ_even f₁ f₂ x₀ hn]
    · rw [Nat.succ_add, altChain_succ_odd f₁ f₂ x₀ (fun h ↦ hn (hnm.mp h)), ih,
        altChain_succ_odd f₁ f₂ x₀ hn]

private lemma altChain_mod_eq {X : Type*} (f₁ f₂ : X → X) (x₀ : X) {m : ℕ} (hm_pos : 0 < m)
    (hm : Even m) (hper : altChain f₁ f₂ x₀ m = x₀) :
    ∀ n : ℕ, altChain f₁ f₂ x₀ (n % m) = altChain f₁ f₂ x₀ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < m
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : m ≤ n := Nat.le_of_not_lt hlt
      have hsub : n - m < n := Nat.sub_lt (lt_of_lt_of_le hm_pos hge) hm_pos
      rw [← Nat.sub_add_cancel hge, Nat.add_mod_right, altChain_period f₁ f₂ x₀ hm hper]
      exact ih (n - m) hsub

private lemma altChain_range_closed {X : Type*} (f₁ f₂ : X → X)
    (hf₁_invol : ∀ x, f₁ (f₁ x) = x) (hf₂_invol : ∀ x, f₂ (f₂ x) = x)
    (y : X) {m : ℕ} (hm_pos : 0 < m) (hm : Even m) (hper : altChain f₁ f₂ y m = y) :
    ∀ z ∈ Set.range (altChain f₁ f₂ y),
      f₁ z ∈ Set.range (altChain f₁ f₂ y) ∧ f₂ z ∈ Set.range (altChain f₁ f₂ y) := by
  rintro z ⟨r, rfl⟩
  constructor
  · by_cases hr : Even r
    · exact ⟨r + 1, altChain_succ_even f₁ f₂ y hr⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hr (h0 ▸ (by decide : Even 0))
      have hev : Even (r - 1) := by rw [Nat.even_iff] at hr ⊢; omega
      refine ⟨r - 1, ?_⟩
      calc altChain f₁ f₂ y (r - 1) = f₁ (f₁ (altChain f₁ f₂ y (r - 1))) :=
            (hf₁_invol _).symm
        _ = f₁ (altChain f₁ f₂ y ((r - 1) + 1)) := by rw [altChain_succ_even f₁ f₂ y hev]
        _ = f₁ (altChain f₁ f₂ y r) := by rw [Nat.sub_add_cancel hr_pos]
  · by_cases hr : Even r
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hodd : ¬ Even (m - 1) := by rw [Nat.even_iff] at hm ⊢; omega
        refine ⟨m - 1, ?_⟩
        calc altChain f₁ f₂ y (m - 1) = f₂ (f₂ (altChain f₁ f₂ y (m - 1))) :=
              (hf₂_invol _).symm
          _ = f₂ (altChain f₁ f₂ y ((m - 1) + 1)) := by rw [altChain_succ_odd f₁ f₂ y hodd]
          _ = f₂ (altChain f₁ f₂ y m) := by rw [Nat.sub_add_cancel hm_pos]
          _ = f₂ y := by rw [hper]
      · have hodd : ¬ Even (r - 1) := by rw [Nat.even_iff] at hr ⊢; omega
        refine ⟨r - 1, ?_⟩
        calc altChain f₁ f₂ y (r - 1) = f₂ (f₂ (altChain f₁ f₂ y (r - 1))) :=
              (hf₂_invol _).symm
          _ = f₂ (altChain f₁ f₂ y ((r - 1) + 1)) := by rw [altChain_succ_odd f₁ f₂ y hodd]
          _ = f₂ (altChain f₁ f₂ y r) := by rw [Nat.sub_add_cancel hr_pos]
    · exact ⟨r + 1, altChain_succ_odd f₁ f₂ y hr⟩

/-- Every $1$-homogeneous space $X$ of cardinality $n = 2(2k + 1)$ with $2k + 1$ prime has at most
$3k + 2$ distinct distances. -/
theorem distCard_le_of_two_mul_prime {X : Type*} [MetricSpace X] [Finite X] {k : ℕ}
    (hp : Nat.Prime (2 * k + 1)) (hcard : Nat.card X = 2 * (2 * k + 1))
    (h1 : IsHomogeneousOfDegree X 1) : distCard X ≤ 3 * k + 2 := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Nonempty X := Fintype.card_pos_iff.mp
    (by rw [← Nat.card_eq_fintype_card, hcard]; positivity)
  by_contra! hgt
  have hS_fin : (singletonDistSet X).Finite :=
    (distSet_finite X).subset singletonDistSet_subset_distSet
  have h2_bound := two_mul_distCard_le_singleton_add_card h1
  have hk_pos : 1 ≤ k := by have := hp.two_le; omega
  have hS_ge : 2 * k + 4 ≤ (singletonDistSet X).ncard := by rw [hcard] at h2_bound; omega
  have h0S : (0 : ℝ) ∈ singletonDistSet X := zero_mem_singletonDistSet
  have hS0_ge : 2 ≤ (singletonDistSet X \ {0}).ncard := by
    have hdiff := Set.ncard_sdiff_singleton_of_mem h0S
    omega
  obtain ⟨s₁, hs₁_mem, s₂, hs₂_mem, hsne⟩ :=
    (Set.one_lt_ncard (hS_fin.sdiff)).mp (by omega : 1 < (singletonDistSet X \ {0}).ncard)
  have hs₁ : s₁ ∈ singletonDistSet X := hs₁_mem.1
  have hs₂ : s₂ ∈ singletonDistSet X := hs₂_mem.1
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne
    (nonneg_of_mem_distSet (singletonDistSet_subset_distSet hs₁)) (Ne.symm hs₁_mem.2)
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne
    (nonneg_of_mem_distSet (singletonDistSet_subset_distSet hs₂)) (Ne.symm hs₂_mem.2)
  let f₁ : X → X := fun x ↦ (hs₁ x).choose
  let f₂ : X → X := fun x ↦ (hs₂ x).choose
  have hf₁d : ∀ x : X, dist x (f₁ x) = s₁ := fun x ↦ (hs₁ x).choose_spec.1
  have hf₂d : ∀ x : X, dist x (f₂ x) = s₂ := fun x ↦ (hs₂ x).choose_spec.1
  have hf₁u : ∀ x {y : X}, dist x y = s₁ → y = f₁ x := fun x _ h ↦ (hs₁ x).choose_spec.2 _ h
  have hf₂u : ∀ x {y : X}, dist x y = s₂ → y = f₂ x := fun x _ h ↦ (hs₂ x).choose_spec.2 _ h
  have hf₁_invol : ∀ x : X, f₁ (f₁ x) = x := fun x ↦
    (hf₁u (f₁ x) ((dist_comm _ _).trans (hf₁d x))).symm
  have hf₂_invol : ∀ x : X, f₂ (f₂ x) = x := fun x ↦
    (hf₂u (f₂ x) ((dist_comm _ _).trans (hf₂d x))).symm
  have hf₁_inj : Function.Injective f₁ := fun a b h ↦ by
    rw [← hf₁_invol a, ← hf₁_invol b, h]
  have hf₂_inj : Function.Injective f₂ := fun a b h ↦ by
    rw [← hf₂_invol a, ← hf₂_invol b, h]
  have hf₁_ne : ∀ x : X, f₁ x ≠ x := fun x h ↦
    hs₁_pos.ne' (by simpa [h, dist_self] using (hf₁d x).symm)
  have hf₂_ne : ∀ x : X, f₂ x ≠ x := fun x h ↦
    hs₂_pos.ne' (by simpa [h, dist_self] using (hf₂d x).symm)
  have hf₂_f₁_ne : ∀ x : X, f₂ (f₁ x) ≠ x := fun x h ↦ hsne <| calc
    s₁ = dist x (f₁ x) := (hf₁d x).symm
    _ = dist (f₂ (f₁ x)) (f₁ x) := by rw [h]
    _ = dist (f₁ x) (f₂ (f₁ x)) := dist_comm _ _
    _ = s₂ := hf₂d (f₁ x)
  have hf₁_comm : ∀ (g : X ≃ᵢ X) (x : X), g (f₁ x) = f₁ (g x) := fun g x ↦
    hf₁u (g x) ((g.dist_eq x (f₁ x)).trans (hf₁d x))
  have hf₂_comm : ∀ (g : X ≃ᵢ X) (x : X), g (f₂ x) = f₂ (g x) := fun g x ↦
    hf₂u (g x) ((g.dist_eq x (f₂ x)).trans (hf₂d x))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let seq := altChain f₁ f₂ x₀
  have hrep : ∃ m : ℕ, 0 < m ∧ ∃ i < m, seq m = seq i := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨b, Nat.zero_lt_of_lt hlt, a, hlt, hab_eq.symm⟩
    · exact ⟨a, Nat.zero_lt_of_lt hgt, b, hgt, hab_eq⟩
  let m := Nat.find hrep
  have hm_pos : 0 < m := (Nat.find_spec hrep).1
  have hm_min : ∀ m', 0 < m' → (∃ i < m', seq m' = seq i) → m ≤ m' := fun _ h1 h2 ↦
    Nat.find_min' hrep ⟨h1, h2⟩
  have hi0 : ∀ i < m, seq m = seq i → i = 0 := by
    intro i him hmi
    by_contra hi_pos
    have hi_pos' : 0 < i := Nat.pos_of_ne_zero hi_pos
    have hm2 : 2 ≤ m := by omega
    by_cases hm_ev : Even m <;> by_cases hi_ev : Even i
    · have hm1_odd : ¬ Even (m - 1) := by rw [Nat.even_iff] at hm_ev ⊢; omega
      have hi1_odd : ¬ Even (i - 1) := by rw [Nat.even_iff] at hi_ev ⊢; omega
      have h1 : seq (m - 1 + 1) = seq (i - 1 + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hi_pos'] using hmi
      dsimp only [seq] at h1
      rw [altChain_succ_odd f₁ f₂ x₀ hm1_odd, altChain_succ_odd f₁ f₂ x₀ hi1_odd] at h1
      exact absurd (hm_min (m - 1) (by omega) ⟨i - 1, by omega, hf₂_inj h1⟩) (by omega)
    · have hne1 : m ≠ i + 1 := fun h ↦ by
        dsimp only [seq] at hmi
        rw [h, altChain_succ_odd f₁ f₂ x₀ hi_ev] at hmi
        exact hf₂_ne _ hmi
      have hlt : i + 1 < m - 1 := by rw [Nat.even_iff] at hm_ev hi_ev; omega
      have hm1_odd : ¬ Even (m - 1) := by rw [Nat.even_iff] at hm_ev ⊢; omega
      have h1 : f₂ (seq (m - 1)) = seq i := by
        dsimp only [seq]; rw [← altChain_succ_odd f₁ f₂ x₀ hm1_odd, Nat.sub_add_cancel hm_pos]
        exact hmi
      have h2 : seq (i + 1) = seq (m - 1) := by
        dsimp only [seq] at h1 ⊢
        rw [altChain_succ_odd f₁ f₂ x₀ hi_ev, ← h1, hf₂_invol]
      exact absurd (hm_min (m - 1) (by omega) ⟨i + 1, hlt, h2.symm⟩) (by omega)
    · have hne1 : m ≠ i + 1 := fun h ↦ by
        dsimp only [seq] at hmi
        rw [h, altChain_succ_even f₁ f₂ x₀ hi_ev] at hmi
        exact hf₁_ne _ hmi
      have hlt : i + 1 < m - 1 := by rw [Nat.even_iff] at hm_ev hi_ev; omega
      have hm1_ev : Even (m - 1) := by rw [Nat.even_iff] at hm_ev ⊢; omega
      have h1 : f₁ (seq (m - 1)) = seq i := by
        dsimp only [seq]; rw [← altChain_succ_even f₁ f₂ x₀ hm1_ev, Nat.sub_add_cancel hm_pos]
        exact hmi
      have h2 : seq (i + 1) = seq (m - 1) := by
        dsimp only [seq] at h1 ⊢
        rw [altChain_succ_even f₁ f₂ x₀ hi_ev, ← h1, hf₁_invol]
      exact absurd (hm_min (m - 1) (by omega) ⟨i + 1, hlt, h2.symm⟩) (by omega)
    · have hm1_ev : Even (m - 1) := by rw [Nat.even_iff] at hm_ev ⊢; omega
      have hi1_ev : Even (i - 1) := by rw [Nat.even_iff] at hi_ev ⊢; omega
      have h1 : seq (m - 1 + 1) = seq (i - 1 + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hi_pos'] using hmi
      dsimp only [seq] at h1
      rw [altChain_succ_even f₁ f₂ x₀ hm1_ev, altChain_succ_even f₁ f₂ x₀ hi1_ev] at h1
      exact absurd (hm_min (m - 1) (by omega) ⟨i - 1, by omega, hf₁_inj h1⟩) (by omega)
  have hseq_m : seq m = x₀ := by
    obtain ⟨i, him, hmi⟩ := (Nat.find_spec hrep).2
    rwa [hi0 i him hmi] at hmi
  have hseq_inj : ∀ i j : ℕ, i < m → j < m → seq i = seq j → i = j := by
    intro i j him hjm hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hm_min j (Nat.zero_lt_of_lt hlt) ⟨i, hlt, hij.symm⟩) (by omega)
    · exact absurd (hm_min i (Nat.zero_lt_of_lt hgt) ⟨j, hgt, hij⟩) (by omega)
  have hm_even : Even m := by
    by_contra hm_odd
    rcases show m = 1 ∨ 3 ≤ m by rw [Nat.even_iff] at hm_odd; omega with hm1 | hm3
    · have h1 : seq 1 = x₀ := hm1 ▸ hseq_m
      dsimp only [seq] at h1
      rw [altChain_succ_even f₁ f₂ x₀ (by decide : Even 0)] at h1
      exact hf₁_ne x₀ h1
    · have hm1_ev : Even (m - 1) := by rw [Nat.even_iff] at hm_odd ⊢; omega
      have h1 : f₁ (seq (m - 1)) = x₀ := by
        dsimp only [seq]; rw [← altChain_succ_even f₁ f₂ x₀ hm1_ev, Nat.sub_add_cancel hm_pos]
        exact hseq_m
      have h2 : seq (m - 1) = seq 1 := by
        dsimp only [seq] at h1 ⊢
        calc altChain f₁ f₂ x₀ (m - 1) = f₁ (f₁ (altChain f₁ f₂ x₀ (m - 1))) :=
              (hf₁_invol _).symm
          _ = f₁ x₀ := by rw [h1]
          _ = altChain f₁ f₂ x₀ 1 :=
              (altChain_succ_even f₁ f₂ x₀ (by decide : Even 0)).symm
      exact absurd (hseq_inj (m - 1) 1 (by omega) (by omega) h2) (by omega)
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by rw [Nat.even_iff] at hm_even; omega
    have h2 : seq 2 = x₀ := hm2 ▸ hseq_m
    dsimp only [seq] at h2
    rw [altChain_succ_odd f₁ f₂ x₀ (by decide : ¬ Even 1),
      altChain_succ_even f₁ f₂ x₀ (by decide : Even 0)] at h2
    exact hf₂_f₁_ne x₀ h2
  have hper_all : ∀ y : X, altChain f₁ f₂ y m = y := fun y ↦ by
    obtain ⟨g, rfl⟩ := isHomogeneousOfDegree_one_iff.mp h1 x₀ y
    rw [← altChain_aut_comm f₁ f₂ hf₁_comm hf₂_comm g x₀ m]
    exact congrArg g hseq_m
  have hrange_fin : ∀ y : X,
      Set.range (altChain f₁ f₂ y) = (fun r : Fin m ↦ altChain f₁ f₂ y r.1) '' Set.univ ∧
        Function.Injective (fun r : Fin m ↦ altChain f₁ f₂ y r.1) := fun y ↦ by
    obtain ⟨g, rfl⟩ := isHomogeneousOfDegree_one_iff.mp h1 x₀ y
    refine ⟨?_, fun r₁ r₂ heq ↦ Fin.ext ?_⟩
    · ext z
      simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n % m, Nat.mod_lt n hm_pos⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, hr⟩⟩
      rw [altChain_mod_eq f₁ f₂ _ hm_pos hm_even (hper_all (g x₀)) n]; exact hn
    · dsimp only at heq
      rw [← altChain_aut_comm f₁ f₂ hf₁_comm hf₂_comm g x₀ r₁.1,
        ← altChain_aut_comm f₁ f₂ hf₁_comm hf₂_comm g x₀ r₂.1] at heq
      exact hseq_inj r₁.1 r₂.1 r₁.isLt r₂.isLt (g.injective heq)
  have hncard_orbit : ∀ y : X, (Set.range (altChain f₁ f₂ y)).ncard = m := fun y ↦ by
    obtain ⟨hrg, hinj⟩ := hrange_fin y
    rw [hrg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  have hsub_orbit : ∀ {y z : X}, z ∈ Set.range (altChain f₁ f₂ y) →
      Set.range (altChain f₁ f₂ z) = Set.range (altChain f₁ f₂ y) := by
    intro y z hz
    have hcl := altChain_range_closed f₁ f₂ hf₁_invol hf₂_invol y hm_pos hm_even (hper_all y)
    have hsub : Set.range (altChain f₁ f₂ z) ⊆ Set.range (altChain f₁ f₂ y) := by
      rintro _ ⟨j, rfl⟩
      induction j with
      | zero => exact hz
      | succ j ih =>
        by_cases hj : Even j
        · rw [altChain_succ_even f₁ f₂ z hj]; exact (hcl _ ih).1
        · rw [altChain_succ_odd f₁ f₂ z hj]; exact (hcl _ ih).2
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hncard_orbit z, hncard_orbit y])
      (Set.toFinite _)
  let orbSetoid : Setoid X :=
    { r := fun y z ↦ z ∈ Set.range (altChain f₁ f₂ y)
      iseqv :=
        { refl := fun y ↦ ⟨0, rfl⟩
          symm := fun {y z} hyz ↦ by rw [hsub_orbit hyz]; exact ⟨0, rfl⟩
          trans := fun {y z w} hyz hzw ↦ by rwa [← hsub_orbit hyz] } }
  have hm_dvd : m ∣ Nat.card X := by
    have _ : Fintype (Quotient orbSetoid) := Fintype.ofFinite _
    let eFib : (c : Quotient orbSetoid) × EquivClass orbSetoid c ≃ X :=
      Equiv.sigmaFiberEquiv (Quotient.mk orbSetoid)
    have hcard_mul : Nat.card X = Nat.card (Quotient orbSetoid) * m := by
      rw [← Nat.card_congr eFib, Nat.card_sigma]
      have hconst : ∀ c : Quotient orbSetoid, Nat.card (EquivClass orbSetoid c) = m := fun c ↦ by
        have hEq : EquivClass orbSetoid c = Set.range (altChain f₁ f₂ c.out) := by
          ext z
          change ⟦z⟧ = c ↔ z ∈ Set.range (altChain f₁ f₂ c.out)
          nth_rw 1 [← Quotient.out_eq c]
          rw [Quotient.eq]
          change c.out ∈ Set.range (altChain f₁ f₂ z) ↔ z ∈ Set.range (altChain f₁ f₂ c.out)
          exact ⟨fun h ↦ (hsub_orbit h).symm ▸ ⟨0, rfl⟩,
            fun h ↦ hsub_orbit h ▸ ⟨0, rfl⟩⟩
        rw [Nat.card_coe_set_eq, hEq, hncard_orbit]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    exact ⟨Nat.card (Quotient orbSetoid), by rw [hcard_mul, mul_comm]⟩
  have hm_eq : m = 4 * k + 2 := by
    rw [hcard] at hm_dvd
    obtain ⟨d, hd⟩ := hm_even
    have hdvd : d ∣ 2 * k + 1 := by
      rw [show m = 2 * d by omega] at hm_dvd
      exact (Nat.mul_dvd_mul_iff_left zero_lt_two).mp hm_dvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · omega
  have hsurj_seq : ∀ x : X, ∃ r : ℕ, r < m ∧ seq r = x := fun x ↦ by
    have hEq : Set.range seq = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ, hncard_orbit, hm_eq, hcard]; omega) Set.finite_univ
    obtain ⟨n, hn⟩ := hEq.symm.subset (Set.mem_univ x)
    refine ⟨n % m, Nat.mod_lt n hm_pos, ?_⟩
    dsimp only [seq] at hn ⊢
    rw [altChain_mod_eq f₁ f₂ x₀ hm_pos hm_even hseq_m n]; exact hn
  have hsymm_dist : ∀ i : ℕ, Even i → i ≤ m →
      dist (seq (m - i)) x₀ = dist x₀ (seq i) := fun i hi_ev him ↦ by
    obtain ⟨g, hg⟩ := isHomogeneousOfDegree_one_iff.mp h1 x₀ (seq i)
    have hgi : g (seq (m - i)) = x₀ := by
      dsimp only [seq] at hg ⊢
      rw [altChain_aut_comm f₁ f₂ hf₁_comm hf₂_comm g x₀ (m - i), hg,
        altChain_even_shift f₁ f₂ x₀ i hi_ev (m - i), Nat.add_sub_cancel' him]
      exact hseq_m
    calc dist (seq (m - i)) x₀ = dist (g (seq (m - i))) (g x₀) := (g.dist_eq _ _).symm
      _ = dist x₀ (seq i) := by rw [hgi, hg]
  let evenVals : Set ℝ := (fun t : ℕ ↦ dist x₀ (seq (2 * t))) '' (Finset.range (k + 1) : Set ℕ)
  let oddVals : Set ℝ := (fun r : Fin (2 * k + 1) ↦ dist x₀ (seq (2 * r.1 + 1))) '' Set.univ
  have hD_sub : distSet X ⊆ evenVals ∪ oddVals := by
    intro d hd
    obtain ⟨y, hy⟩ := h1.exists_dist_eq_of_mem_distSet hd x₀
    obtain ⟨r, hr_lt, rfl⟩ := hsurj_seq y
    rw [← hy]
    by_cases hr : Even r
    · left
      obtain ⟨u, rfl⟩ := hr
      by_cases hu : u ≤ k
      · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by ring_nf⟩
      · refine ⟨2 * k + 1 - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        have hev : Even (2 * (2 * k + 1 - u)) := even_two_mul _
        have hle : 2 * (2 * k + 1 - u) ≤ m := by omega
        have hm_sub : m - 2 * (2 * k + 1 - u) = u + u := by omega
        have hsymm := hsymm_dist (2 * (2 * k + 1 - u)) hev hle
        rw [hm_sub, dist_comm] at hsymm
        exact hsymm.symm
    · right
      rw [Nat.even_iff] at hr
      refine ⟨⟨r / 2, by omega⟩, Set.mem_univ _, ?_⟩
      dsimp only
      rw [show 2 * (r / 2) + 1 = r by omega]
  have heven_card : evenVals.ncard ≤ k + 1 :=
    (Set.ncard_image_le (Finset.finite_toSet (Finset.range (k + 1)))).trans
      (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hodd_card : oddVals.ncard ≤ 2 * k + 1 :=
    (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_fin])
  have hD_le : distCard X ≤ 3 * k + 2 := by
    rw [distCard_def]
    calc (distSet X).ncard ≤ (evenVals ∪ oddVals).ncard :=
          Set.ncard_le_ncard hD_sub (((Finset.finite_toSet _).image _).union
            (Set.finite_univ.image _))
      _ ≤ evenVals.ncard + oddVals.ncard := Set.ncard_union_le _ _
      _ ≤ (k + 1) + (2 * k + 1) := Nat.add_le_add heven_card hodd_card
      _ = 3 * k + 2 := by omega
  omega

/-- For $n = 2(2k + 1)$ with $2k + 1$ prime, $\Delta_1(n) = \alpha_n = 3k + 2$. -/
theorem deltaHom_one_eq_alphaBound_of_two_mul_prime {k : ℕ} (hp : Nat.Prime (2 * k + 1)) :
    deltaHom 1 (2 * (2 * k + 1)) = alphaBound (2 * (2 * k + 1)) ∧
      alphaBound (2 * (2 * k + 1)) = 3 * k + 2 := by
  have halpha : alphaBound (2 * (2 * k + 1)) = 3 * k + 2 := by
    simpa using alphaBound_two_mul (m := 0) (k := k)
  have hpos : 0 < 2 * (2 * k + 1) := by positivity
  have hle : deltaHom 1 (2 * (2 * k + 1)) ≤ 3 * k + 2 := by
    obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 1) hpos
    rw [← hd]
    exact @distCard_le_of_two_mul_prime (Fin (2 * (2 * k + 1))) m inferInstance k hp
      (Nat.card_fin _) hm
  have hge : 3 * k + 2 ≤ deltaHom 1 (2 * (2 * k + 1)) := halpha ▸ alphaBound_le_deltaHom_one hpos
  exact ⟨(le_antisymm hle hge).trans halpha.symm, halpha⟩

end TwoTimesPrime

/-! ### Non-power-of-two upper bound: $\Delta_1(n) \le n - 2$ for $n \ge 7$ -/

section NonTwoPowBound

/-- Every finite Boolean metric space has cardinality equal to a power of $2$. -/
theorem IsBooleanMetricSpace.exists_card_eq_two_pow {X : Type*} [MetricSpace X] [Finite X]
    (hB : IsBooleanMetricSpace X) : ∃ m : ℕ, Nat.card X = 2 ^ m := by
  obtain ⟨a⟩ := hB.nonempty
  have hbij : Function.Bijective (evalMap a) :=
    isUniquelyHomogeneousOfDegree_one_iff_bijective_evalMap.mp
      hB.isUniquelyHomogeneousOfDegree_one a
  have _ : Finite (X ≃ᵢ X) := Finite.of_injective _ hbij.injective
  obtain ⟨m, hm⟩ := hB.isBooleanGroup.exists_card_eq_two_pow
  exact ⟨m, (Nat.card_congr (Equiv.ofBijective (evalMap a) hbij)).symm.trans hm⟩

/-- Every finite $1$-homogeneous metric space $X$ of non-power-of-two cardinality $n \ge 7$
satisfies $\delta(X) \le n - 2$. -/
theorem distCard_le_card_sub_two {X : Type*} [MetricSpace X] [Finite X] {n : ℕ}
    (hn : 7 ≤ n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) (hcard : Nat.card X = n)
    (h1 : IsHomogeneousOfDegree X 1) : distCard X ≤ n - 2 := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, hcard]; omega)
  by_contra! hgt
  have hle_n : distCard X ≤ n := hcard ▸ distCard_le_card_of_one_homogeneous h1
  have hne_n : distCard X ≠ n := fun heq ↦ by
    obtain ⟨m, hm⟩ := (isUltrahomogeneous_and_two_pow_of_distCard_eq_card h1 (hcard.symm ▸ heq)).2
    exact hnot m (hcard.symm.trans hm)
  have hd_eq : distCard X = n - 1 := by omega
  have hSD : singletonDistSet X ⊆ distSet X := singletonDistSet_subset_distSet
  have hD_fin : (distSet X).Finite := distSet_finite X
  have hS_fin : (singletonDistSet X).Finite := hD_fin.subset hSD
  have hS_ne : (singletonDistSet X).ncard ≠ n - 1 := fun hSeq ↦ by
    have hSD_eq : singletonDistSet X = distSet X :=
      Set.eq_of_subset_of_ncard_le hSD (by rw [← distCard_def, hd_eq, hSeq]) hD_fin
    have hfree : IsIsoscelesFree X := h1.singletonDistSet_eq_distSet_iff.mp hSD_eq
    have heq : distCard X = n := hcard ▸ (distCard_eq_card_iff_isIsoscelesFree h1).mpr hfree
    exact hne_n heq
  have h2_bound := two_mul_distCard_le_singleton_add_card h1
  have hS_le : (singletonDistSet X).ncard ≤ distCard X := Set.ncard_le_ncard hSD hD_fin
  have hS_eq : (singletonDistSet X).ncard = n - 2 := by
    rw [hd_eq, hcard] at h2_bound
    rw [hd_eq] at hS_le
    omega
  have hdiff_card : (distSet X \ singletonDistSet X).ncard = 1 := by
    rw [Set.ncard_sdiff hSD hS_fin, ← distCard_def, hd_eq, hS_eq]; omega
  obtain ⟨r, hr_sdiff⟩ := Set.ncard_eq_one.mp hdiff_card
  have hr_mem : r ∈ distSet X := by
    have hmem : r ∈ distSet X \ singletonDistSet X := hr_sdiff ▸ Set.mem_singleton r
    exact hmem.1
  have hr_not_sing : r ∉ singletonDistSet X := by
    have hmem : r ∈ distSet X \ singletonDistSet X := hr_sdiff ▸ Set.mem_singleton r
    exact hmem.2
  have hr_pos : 0 < r := lt_of_le_of_ne (nonneg_of_mem_distSet hr_mem)
    (fun h0 ↦ hr_not_sing (h0 ▸ zero_mem_singletonDistSet))
  have hnot_sing_iff : ∀ q : ℝ, q ∈ distSet X → q ∉ singletonDistSet X → q = r := fun q hq1 hq2 ↦
    Set.mem_singleton_iff.mp (hr_sdiff ▸ ⟨hq1, hq2⟩)
  let fiber : X → Finset X := fun x ↦ Finset.univ.filter fun y : X ↦ dist x y = r
  have hfiber_card : ∀ x : X, (fiber x).card = 2 := fun x ↦ by
    let Dfin : Finset ℝ := hD_fin.toFinset
    let Sfin : Finset ℝ := hS_fin.toFinset
    have hSD_fin : Sfin ⊆ Dfin := fun s hs ↦ by
      rw [Set.Finite.mem_toFinset] at hs ⊢; exact hSD hs
    let fib : ℝ → Finset X := fun q ↦ Finset.univ.filter fun y : X ↦ dist x y = q
    have hdisj : Set.PairwiseDisjoint (Dfin : Set ℝ) fib := fun q₁ _ q₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
    have hcover : Dfin.biUnion fib = Finset.univ := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fib, Finset.mem_filter]
      exact ⟨dist x y, (Set.Finite.mem_toFinset hD_fin).mpr (dist_mem_distSet x y), rfl⟩
    have hsum : (∑ q ∈ Dfin, (fib q).card) = n := by
      rw [← Finset.card_biUnion hdisj, hcover, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    have hS_sum : (∑ q ∈ Sfin, (fib q).card) = n - 2 := by
      have h1_fib : ∀ q ∈ Sfin, (fib q).card = 1 := fun q hq ↦ by
        obtain ⟨y, hy, huniq⟩ := ((Set.Finite.mem_toFinset hS_fin).mp hq) x
        have hfeq : fib q = {y} := by
          ext z; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨huniq z, fun h ↦ h ▸ hy⟩
        rw [hfeq, Finset.card_singleton]
      rw [Finset.sum_congr rfl h1_fib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Set.ncard_coe_finset, hS_fin.coe_toFinset, hS_eq]
    have hdiff_fin : Dfin \ Sfin = {r} := by
      ext q
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun hq ↦ hnot_sing_iff q hq.1 hq.2, fun hq ↦ hq ▸ ⟨hr_mem, hr_not_sing⟩⟩
    have hsplit : ∑ q ∈ Dfin, (fib q).card =
        (∑ q ∈ Sfin, (fib q).card) + ∑ q ∈ Dfin \ Sfin, (fib q).card := by
      have h := Finset.sum_sdiff hSD_fin (f := fun q ↦ (fib q).card); omega
    rw [hdiff_fin, Finset.sum_singleton, hS_sum] at hsplit
    change (fib r).card = 2
    omega
  have hpair_step : ∀ u v : X, dist u v = r →
      ∃ w : X, w ≠ u ∧ dist v w = r ∧ ∀ z : X, dist v z = r → z = u ∨ z = w := fun u v huv ↦ by
    have hu_mem : u ∈ fiber v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dist_comm _ _).trans huv⟩
    have her_card : ((fiber v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu_mem, hfiber_card v]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp her_card
    have hw_mem : w ∈ (fiber v).erase u := hw ▸ Finset.mem_singleton_self w
    dsimp only [fiber] at hw_mem
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
    refine ⟨w, hw_mem.1, hw_mem.2, fun z hz ↦ ?_⟩
    have hz_mem : z ∈ fiber v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    by_cases hzu : z = u
    · exact Or.inl hzu
    · right
      have hz_er : z ∈ (fiber v).erase u := Finset.mem_erase.mpr ⟨hzu, hz_mem⟩
      rw [hw, Finset.mem_singleton] at hz_er
      exact hz_er
  let nextPair : X × X → X × X := fun p ↦
    if h : dist p.1 p.2 = r then (p.2, (hpair_step p.1 p.2 h).choose) else p
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [hfiber_card x₀]; decide : 0 < (fiber x₀).card)
  dsimp only [fiber] at hx₁
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
  let seqP : ℕ → X × X := fun i ↦ nextPair^[i] (x₀, x₁)
  let c : ℕ → X := fun i ↦ (seqP i).1
  have hseqP_dist : ∀ i : ℕ, dist (seqP i).1 (seqP i).2 = r ∧ (seqP (i + 1)).1 = (seqP i).2 := by
    intro i
    induction i with
    | zero =>
      refine ⟨hx₁, ?_⟩
      change (nextPair (x₀, x₁)).1 = x₁
      simp [nextPair, hx₁]
    | succ i ih =>
      have hprev : dist (seqP i).1 (seqP i).2 = r := ih.1
      have hnext : seqP (i + 1) = nextPair (seqP i) := Function.iterate_succ_apply' nextPair i _
      have hnext2 : seqP (i + 2) = nextPair (seqP (i + 1)) :=
        Function.iterate_succ_apply' nextPair (i + 1) _
      have hd1 : dist (seqP (i + 1)).1 (seqP (i + 1)).2 = r := by
        rw [hnext]; simp only [nextPair, hprev, ↓reduceDIte]
        exact (hpair_step _ _ hprev).choose_spec.2.1
      refine ⟨hd1, ?_⟩
      rw [hnext2]; simp only [nextPair, hd1, ↓reduceDIte]
  have hc_dist : ∀ i : ℕ, dist (c i) (c (i + 1)) = r := fun i ↦ by
    change dist (seqP i).1 (seqP (i + 1)).1 = r
    rw [(hseqP_dist i).2]; exact (hseqP_dist i).1
  have hc_ne2 : ∀ i : ℕ, c (i + 2) ≠ c i := fun i ↦ by
    have hnext : seqP (i + 1) = nextPair (seqP i) := Function.iterate_succ_apply' nextPair i _
    have hc1 : c (i + 1) = (seqP i).2 := (hseqP_dist i).2
    have hc2 : c (i + 2) = (seqP (i + 1)).2 := (hseqP_dist (i + 1)).2
    rw [hc2, hnext]; simp only [nextPair, (hseqP_dist i).1, ↓reduceDIte]
    exact (hpair_step _ _ (hseqP_dist i).1).choose_spec.1
  have hc_fiber_succ : ∀ i : ℕ, ∀ z : X, dist (c (i + 1)) z = r → z = c i ∨ z = c (i + 2) := by
    intro i z hz
    have hnext : seqP (i + 1) = nextPair (seqP i) := Function.iterate_succ_apply' nextPair i _
    have hc1 : c (i + 1) = (seqP i).2 := (hseqP_dist i).2
    have hc2 : c (i + 2) = (seqP (i + 1)).2 := (hseqP_dist (i + 1)).2
    have hsp := (hpair_step (seqP i).1 (seqP i).2 (hseqP_dist i).1).choose_spec.2.2 z
      (by rwa [← hc1])
    rw [hc2, hnext]
    simp only [nextPair, (hseqP_dist i).1, ↓reduceDIte]
    exact hsp
  have hrep : ∃ k : ℕ, 0 < k ∧ ∃ j < k, c k = c j := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite c
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨b, Nat.zero_lt_of_lt hlt, a, hlt, hab_eq.symm⟩
    · exact ⟨a, Nat.zero_lt_of_lt hgt, b, hgt, hab_eq⟩
  let k := Nat.find hrep
  have hk_pos : 0 < k := (Nat.find_spec hrep).1
  have hk_min : ∀ k', 0 < k' → (∃ j < k', c k' = c j) → k ≤ k' := fun _ h1 h2 ↦
    Nat.find_min' hrep ⟨h1, h2⟩
  have hj0 : ∀ j < k, c k = c j → j = 0 := by
    intro j hjk hkj
    by_contra hj_pos
    have hj_pos' : 0 < j := Nat.pos_of_ne_zero hj_pos
    have hk2 : 2 ≤ k := by omega
    have hz : dist (c ((j - 1) + 1)) (c (k - 1)) = r := by
      rw [Nat.sub_add_cancel hj_pos', ← hkj, dist_comm, ← hc_dist (k - 1),
        Nat.sub_add_cancel hk_pos]
    rcases hc_fiber_succ (j - 1) (c (k - 1)) hz with hleft | hright
    · exact absurd (hk_min (k - 1) (by omega) ⟨j - 1, by omega, hleft⟩) (by omega)
    · rw [show j - 1 + 2 = j + 1 by omega] at hright
      by_cases hjk1 : j + 1 = k - 1
      · have h2 : c (j + 2) = c j := by rw [← hkj, show j + 2 = k by omega]
        exact hc_ne2 j h2
      · by_cases hjk0 : j + 1 = k
        · have h1 : dist (c j) (c k) = r := hjk0 ▸ hc_dist j
          rw [hkj, dist_self] at h1
          exact hr_pos.ne h1
        · have hlt : j + 1 < k - 1 := by omega
          exact absurd (hk_min (k - 1) (by omega) ⟨j + 1, hlt, hright⟩) (by omega)
  have hc_k : c k = c 0 := by
    obtain ⟨j, hjk, hkj⟩ := (Nat.find_spec hrep).2
    rwa [hj0 j hjk hkj] at hkj
  have hc_inj : ∀ a b : ℕ, a < k → b < k → c a = c b → a = b := by
    intro a b hak hbk hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hk_min b (Nat.zero_lt_of_lt hlt) ⟨a, hlt, hab.symm⟩) (by omega)
    · exact absurd (hk_min a (Nat.zero_lt_of_lt hgt) ⟨b, hgt, hab⟩) (by omega)
  have hk_ge3 : 3 ≤ k := by
    by_contra hk_lt
    rcases show k = 1 ∨ k = 2 by omega with hm1 | hm2
    · have h01 : dist (c 0) (c 1) = r := hc_dist 0
      rw [← hm1, hc_k, dist_self] at h01
      exact hr_pos.ne h01
    · exact hc_ne2 0 (by rw [zero_add]; exact (congrArg c hm2).symm.trans hc_k)
  have hfib_c0 : fiber (c 0) = {c 1, c (k - 1)} := by
    have h1_mem : c 1 ∈ fiber (c 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_dist 0⟩
    have hm1_mem : c (k - 1) ∈ fiber (c 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← hc_k, dist_comm, ← hc_dist (k - 1), Nat.sub_add_cancel hk_pos]⟩
    have hne : c 1 ≠ c (k - 1) := fun h ↦ by
      have heq := hc_inj 1 (k - 1) (by omega) (by omega) h; omega
    have hsub : {c 1, c (k - 1)} ⊆ fiber (c 0) := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hfiber_card (c 0), Finset.card_pair hne])).symm
  have hc_k1 : c (k + 1) = c 1 := by
    have hmem : c (k + 1) ∈ fiber (c 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_k ▸ hc_dist k⟩
    rw [hfib_c0, Finset.mem_insert, Finset.mem_singleton] at hmem
    refine hmem.resolve_right fun h ↦ hc_ne2 (k - 1) ?_
    rwa [show k - 1 + 2 = k + 1 by omega]
  have hc_per : ∀ i : ℕ, c (i + k) = c i := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases i with _ | _ | i
      · rw [zero_add]; exact hc_k
      · rw [show 0 + 1 + k = k + 1 by omega, zero_add]; exact hc_k1
      · have hk_eq : i + 2 + k = (i + 1 + k) + 1 := by omega
        have hz : dist (c (i + 1 + k)) (c (i + 2 + k)) = r := by rw [hk_eq]; exact hc_dist _
        rw [ih (i + 1) (by omega)] at hz
        rcases hc_fiber_succ i (c (i + 2 + k)) hz with hleft | hright
        · exfalso
          have heq1 : c (i + 2 + k) = c (i + k) := hleft.trans (ih i (by omega)).symm
          exact hc_ne2 (i + k) (by rwa [show i + k + 2 = i + 2 + k by omega])
        · exact hright
  have hc_mod : ∀ t, c (t % k) = c t := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < k
      · rw [Nat.mod_eq_of_lt ht]
      · have hge : k ≤ t := Nat.le_of_not_lt ht
        rw [← Nat.sub_add_cancel hge, Nat.add_mod_right, hc_per]
        exact ih (t - k) (Nat.sub_lt (lt_of_lt_of_le hk_pos hge) hk_pos)
  have hfib_ci : ∀ i : ℕ, fiber (c i) = {c (i + 1), c (i + k - 1)} := fun i ↦ by
    have h1 : c (i + 1) ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_dist i⟩
    have hm1 : c (i + k - 1) ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have heq1 : c (i + k) = c i := hc_per i
      have hpos : 1 ≤ i + k := by omega
      rw [← heq1, dist_comm, ← hc_dist (i + k - 1), Nat.sub_add_cancel hpos]⟩
    have hne : c (i + 1) ≠ c (i + k - 1) := fun h ↦ by
      have hmod : (i + 1) % k ≠ (i + k - 1) % k := by
        intro hm
        have hkeq : i + k - 1 = i + 1 + (k - 2) := by omega
        rw [hkeq] at hm
        nth_rw 2 [Nat.add_mod] at hm
        rw [Nat.mod_eq_of_lt (by omega : k - 2 < k)] at hm
        have hlt_k : (i + 1) % k < k := Nat.mod_lt _ hk_pos
        by_cases hsum : (i + 1) % k + (k - 2) < k
        · rw [Nat.mod_eq_of_lt hsum] at hm; omega
        · have hsub : (i + 1) % k + (k - 2) - k < k := by omega
          have hwrap : ((i + 1) % k + (k - 2)) % k = (i + 1) % k + (k - 2) - k := by
            nth_rw 1 [show (i + 1) % k + (k - 2) = ((i + 1) % k + (k - 2) - k) + k by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
          rw [hwrap] at hm; omega
      rw [← hc_mod (i + 1), ← hc_mod (i + k - 1)] at h
      exact hmod (hc_inj _ _ (Nat.mod_lt _ hk_pos) (Nat.mod_lt _ hk_pos) h)
    have hsub : {c (i + 1), c (i + k - 1)} ⊆ fiber (c i) := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hfiber_card (c i), Finset.card_pair hne])).symm
  let q := dist (c 1) (c (k - 1))
  have hq_all : ∀ i : ℕ, dist (c (i + 1)) (c (i + k - 1)) = q := fun i ↦ by
    obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 (c 0) (c i)
    have hfim : ∀ z : X, z ∈ fiber (c 0) → f z ∈ fiber (c i) := fun z hz ↦ by
      dsimp only [fiber] at hz ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [← hf, f.dist_eq, hz]
    have h1i : f (c 1) ∈ ({c (i + 1), c (i + k - 1)} : Finset X) := by
      rw [← hfib_ci i]
      exact hfim (c 1) (hfib_c0 ▸ Finset.mem_insert_self _ _)
    have hm1i : f (c (k - 1)) ∈ ({c (i + 1), c (i + k - 1)} : Finset X) := by
      rw [← hfib_ci i]
      exact hfim (c (k - 1)) (hfib_c0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne_f : f (c 1) ≠ f (c (k - 1)) := fun h ↦ by
      have heq := hc_inj 1 (k - 1) (by omega) (by omega) (f.injective h); omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1i hm1i
    rcases h1i with h1a | h1b <;> rcases hm1i with h2a | h2b
    · exact absurd (h1a.trans h2a.symm) hne_f
    · calc dist (c (i + 1)) (c (i + k - 1)) = dist (f (c 1)) (f (c (k - 1))) := by rw [h1a, h2b]
        _ = q := f.dist_eq _ _
    · calc dist (c (i + 1)) (c (i + k - 1)) = dist (c (i + k - 1)) (c (i + 1)) := dist_comm _ _
        _ = dist (f (c 1)) (f (c (k - 1))) := by rw [h1b, h2a]
        _ = q := f.dist_eq _ _
    · exact absurd (h1b.trans h2b.symm) hne_f
  have h02 : dist (c 0) (c 2) = q := by
    have h := hq_all 1
    rw [show 1 + 1 = 2 by omega, show 1 + k - 1 = k by omega, hc_k, dist_comm] at h
    exact h
  have h0k2 : dist (c 0) (c (k - 2)) = q := by
    have h := hq_all (k - 1)
    rw [show k - 1 + 1 = k by omega, hc_k,
      show k - 1 + k - 1 = (k - 2) + k by omega, hc_per (k - 2)] at h
    exact h
  have hk34 : k = 3 ∨ k = 4 := by
    by_cases hqr : q = r
    · rw [hqr] at h02
      have hmem : c 2 ∈ fiber (c 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02⟩
      rw [hfib_c0, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hne21 : c 2 ≠ c 1 := fun h ↦ by
        have h12 := hc_dist 1; rw [h, dist_self] at h12; exact hr_pos.ne h12
      have h2m1 : c 2 = c (k - 1) := hmem.resolve_left hne21
      left
      by_contra hk_ne
      have hk4 : 4 ≤ k := by omega
      exact absurd (hc_inj 2 (k - 1) (by omega) (by omega) h2m1) (by omega)
    · have hmem : q ∈ distSet X := h02 ▸ dist_mem_distSet (c 0) (c 2)
      have hqS : q ∈ singletonDistSet X := by
        by_contra hns
        exact hqr (hnot_sing_iff q hmem hns)
      have h2m2 : c 2 = c (k - 2) := IsSingletonDist.eq_of_dist_eq hqS h02 h0k2
      right
      by_contra hk_ne4
      have hk_cases : k = 3 ∨ 5 ≤ k := by omega
      rcases hk_cases with hk3 | hk5
      · have h12 := hc_dist 1
        have hk2 : k - 2 = 1 := by omega
        rw [hk2] at h2m2
        rw [show 1 + 1 = 2 by omega, h2m2, dist_self] at h12
        exact hr_pos.ne h12
      · exact absurd (hc_inj 2 (k - 2) (by omega) (by omega) h2m2) (by omega)
  have hc_ne_succ : ∀ t : ℕ, c (t + 1) ≠ c (t + k - 1) := fun t h ↦ by
    have hmem : c (t + k - 1) ∈ ({c (t + 1), c (t + k - 1)} : Finset X) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcard_fib := hfiber_card (c t)
    rw [hfib_ci t, ← h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard_fib
    omega
  have hc_in_comp : ∀ t : ℕ, c t ∈ EquivClass (isoGenSetoid X) ⟦c 0⟧ := fun t ↦ by
    induction t with
    | zero => exact mem_equivClass.mpr rfl
    | succ t ih =>
      have hstep : isoGenSetoid X (c t) (c (t + 1)) := Relation.EqvGen.rel _ _
        ⟨c (t + k - 1), (hc_ne_succ t).symm, by
          have hmem : c (t + k - 1) ∈ fiber (c t) := by
            rw [hfib_ci t]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          dsimp only [fiber] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact (hc_dist t).trans hmem.symm⟩
      exact mem_equivClass.mpr ((Quotient.sound hstep).symm.trans (mem_equivClass.mp ih))
  have hc_comp_eq : EquivClass (isoGenSetoid X) ⟦c 0⟧ = Set.range c := by
    apply Set.Subset.antisymm _ (by rintro _ ⟨t, rfl⟩; exact hc_in_comp t)
    intro y hy
    have hrel : isoGenSetoid X (c 0) y := Quotient.eq.mp (mem_equivClass.mp hy).symm
    rw [isoGenSetoid_iff] at hrel
    have haux : ∀ {a b : X},
        Relation.EqvGen (fun p q : X ↦ ∃ z : X, z ≠ q ∧ dist p q = dist p z) a b →
        (a ∈ Set.range c ↔ b ∈ Set.range c) := fun hab ↦ by
      induction hab with
      | rel p s hps =>
        obtain ⟨z, hzs, hdz⟩ := hps
        have hnot_sing : dist p s ∉ singletonDistSet X := fun hs ↦
          hzs (IsSingletonDist.eq_of_dist_eq hs (x := p) rfl hdz.symm).symm
        have hdist_r : dist p s = r := hnot_sing_iff _ (dist_mem_distSet _ _) hnot_sing
        constructor
        · rintro ⟨t, rfl⟩
          have hmem : s ∈ fiber (c t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist_r⟩
          rw [hfib_ci t, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> exact ⟨_, rfl⟩
        · rintro ⟨t, rfl⟩
          have hmem : p ∈ fiber (c t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dist_comm _ _).trans hdist_r⟩
          rw [hfib_ci t, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> exact ⟨_, rfl⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (haux hrel).mp ⟨0, rfl⟩
  have hrange_eq : Set.range c = (fun t : Fin k ↦ c t.1) '' Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t % k, Nat.mod_lt t hk_pos⟩, (hc_mod t).trans ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.1, ht⟩⟩
  have hrange_inj : Function.Injective (fun t : Fin k ↦ c t.1) := fun t₁ t₂ h ↦
    Fin.ext (hc_inj t₁.1 t₂.1 t₁.isLt t₂.isLt h)
  have hcomp_card : Nat.card (EquivClass (isoGenSetoid X) ⟦c 0⟧) = k := by
    rw [Nat.card_coe_set_eq, hc_comp_eq, hrange_eq, Set.ncard_image_of_injective _ hrange_inj,
      Set.ncard_univ, Nat.card_fin]
  have _ : Fintype (Quotient (isoGenSetoid X)) := Fintype.ofFinite _
  have hq_le2 : Nat.card (Quotient (isoGenSetoid X)) ≤ 2 := by
    by_contra! hgt2
    rw [Nat.card_eq_fintype_card] at hgt2
    obtain ⟨q₀, q₁, q₂, h01, h02, h12⟩ := Fintype.two_lt_card_iff.mp hgt2
    have hB : IsBooleanMetricSpace X :=
      (isBoolean_of_three_isoGen_components h1 ⟨q₀, q₁, q₂, h01, h12, h02⟩).2
    obtain ⟨m, hm⟩ := hB.exists_card_eq_two_pow
    exact hnot m (hcard.symm.trans hm)
  have _ (q : Quotient (isoGenSetoid X)) : Finite (EquivClass (isoGenSetoid X) q) :=
    Subtype.finite
  let eFib : (q : Quotient (isoGenSetoid X)) × EquivClass (isoGenSetoid X) q ≃ X :=
    Equiv.sigmaFiberEquiv (Quotient.mk (isoGenSetoid X))
  have hcard_mul : n = Nat.card (Quotient (isoGenSetoid X)) * k := by
    rw [← hcard, ← Nat.card_congr eFib, Nat.card_sigma]
    have hconst : ∀ q : Quotient (isoGenSetoid X),
        Nat.card (EquivClass (isoGenSetoid X) q) = k := fun q ↦ by
      obtain ⟨ec⟩ := equivClass_isoGenSetoid_isometryEquiv h1 q ⟦c 0⟧
      exact (Nat.card_congr ec.toEquiv).trans hcomp_card
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ Nat.card (Quotient (isoGenSetoid X)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟦c 0⟧⟩
  have hq_12 : Nat.card (Quotient (isoGenSetoid X)) = 1 ∨
      Nat.card (Quotient (isoGenSetoid X)) = 2 := by omega
  rcases hq_12 with hq1 | hq2 <;> rcases hk34 with hk3 | hk4
  · rw [hq1, hk3] at hcard_mul; omega
  · rw [hq1, hk4] at hcard_mul; omega
  · rw [hq2, hk3] at hcard_mul; omega
  · rw [hq2, hk4] at hcard_mul; exact hnot 3 (by omega)

/-- For every non-power-of-two $n \ge 7$, $\Delta_1(n) \le n - 2$. -/
theorem deltaHom_one_le_sub_two {n : ℕ} (hn : 7 ≤ n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    deltaHom 1 n ≤ n - 2 := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 1) (by omega : 0 < n)
  rw [← hd]
  exact @distCard_le_card_sub_two (Fin n) m inferInstance n hn hnot (Nat.card_fin n) hm

end NonTwoPowBound

/-! ### Summary inequalities and small-order table ($1 \le n \le 20$) -/

section SummaryAndTable

/-- Summary inequality chain for every $n > 0$:
$\Delta_\omega(n) = \Delta_2(n) = \beta_n \le \alpha_n \le \Delta_1(n) \le n$. -/
theorem delta_chain_of_pos {n : ℕ} (hn : 0 < n) :
    deltaUltra n = deltaHom 2 n ∧ deltaHom 2 n = betaBound n ∧
      betaBound n ≤ alphaBound n ∧ alphaBound n ≤ deltaHom 1 n ∧ deltaHom 1 n ≤ n :=
  ⟨(deltaUltra_eq_betaBound hn).trans (deltaHom_two_eq_betaBound hn).symm,
    deltaHom_two_eq_betaBound hn, betaBound_le_alphaBound n, alphaBound_le_deltaHom_one hn,
    deltaHom_le_self Nat.one_pos hn⟩

/-- Whenever $n > 0$ is a power of two or odd,
$\Delta_1(n) = \Delta_2(n) = \beta_n = \alpha_n$. -/
theorem deltaHom_one_eq_of_two_pow_or_odd {n : ℕ} (hn : 0 < n)
    (h : (∃ m : ℕ, n = 2 ^ m) ∨ ¬ Even n) :
    deltaHom 1 n = deltaHom 2 n ∧ deltaHom 2 n = betaBound n ∧ betaBound n = alphaBound n := by
  rcases h with ⟨m, rfl⟩ | hodd
  · have h1 := (deltaUltra_eq_deltaHom_one_eq_of_two_pow m).2
    have h2 := (deltaHom_two_eq_betaBound hn).trans (betaBound_two_pow m)
    rw [h1, h2, betaBound_two_pow, alphaBound_two_pow]
    exact ⟨rfl, rfl, rfl⟩
  · have hn_odd : n = 2 * (n / 2) + 1 := by rw [Nat.even_iff] at hodd; omega
    rw [hn_odd]
    have h := deltaHom_one_eq_betaBound_of_odd (n / 2)
    refine ⟨h.1.trans h.2.1.symm, h.2.1, ?_⟩
    rw [h.2.2, alphaBound_odd]

/-- Joint summary of the chain $\Delta_\omega(n) = \Delta_2(n) = \beta_n \le \alpha_n \le
\Delta_1(n) \le n$, equality for powers of two and odd $n$, exact formula $\Delta_1(2p) =
3k + 2$ for odd primes $p = 2k + 1$, and $\Delta_1(n) \le n - 2$ for non-powers-of-two
$n \ge 7$. -/
theorem section_summary_bullets :
    (∀ n : ℕ, 0 < n → deltaUltra n = deltaHom 2 n ∧ deltaHom 2 n = betaBound n ∧
        betaBound n ≤ alphaBound n ∧ alphaBound n ≤ deltaHom 1 n ∧ deltaHom 1 n ≤ n) ∧
      (∀ n : ℕ, 0 < n → (∃ m : ℕ, n = 2 ^ m) ∨ ¬ Even n →
        deltaHom 1 n = deltaHom 2 n ∧ deltaHom 2 n = betaBound n ∧ betaBound n = alphaBound n) ∧
      (∀ k : ℕ, Nat.Prime (2 * k + 1) →
        deltaHom 1 (2 * (2 * k + 1)) = alphaBound (2 * (2 * k + 1)) ∧
          alphaBound (2 * (2 * k + 1)) = 3 * k + 2) ∧
      (∀ n : ℕ, 7 ≤ n → (∀ m : ℕ, n ≠ 2 ^ m) → deltaHom 1 n ≤ n - 2) :=
  ⟨fun _ hn ↦ delta_chain_of_pos hn, fun _ hn h ↦ deltaHom_one_eq_of_two_pow_or_odd hn h,
    fun _ hp ↦ deltaHom_one_eq_alphaBound_of_two_mul_prime hp,
    fun _ hn hnot ↦ deltaHom_one_le_sub_two hn hnot⟩

private lemma table_row_two_pow (m : ℕ) :
    deltaHom 2 (2 ^ m) = 2 ^ m ∧ deltaHom 1 (2 ^ m) = 2 ^ m := by
  have hp : 0 < 2 ^ m := pow_pos zero_lt_two m
  exact ⟨(deltaHom_two_eq_betaBound hp).trans (betaBound_two_pow m),
    (deltaUltra_eq_deltaHom_one_eq_of_two_pow m).2⟩

private lemma table_row_odd (k : ℕ) :
    deltaHom 2 (2 * k + 1) = k + 1 ∧ deltaHom 1 (2 * k + 1) = k + 1 := by
  have h := deltaHom_one_eq_betaBound_of_odd k
  exact ⟨h.2.1.trans h.2.2, h.1.trans h.2.2⟩

private lemma table_row_two_mul_prime {k : ℕ} (hp : Nat.Prime (2 * k + 1)) :
    deltaHom 2 (2 * (2 * k + 1)) = 2 * (k + 1) ∧ deltaHom 1 (2 * (2 * k + 1)) = 3 * k + 2 := by
  have hn : 0 < 2 * (2 * k + 1) := by positivity
  have hb : betaBound (2 * (2 * k + 1)) = 2 * (k + 1) := by
    simpa [pow_one] using betaBound_eq (n := 2 * (2 * k + 1)) (m := 1) (k := k) rfl
  have h1 := deltaHom_one_eq_alphaBound_of_two_mul_prime hp
  exact ⟨(deltaHom_two_eq_betaBound hn).trans hb, h1.1.trans h1.2⟩

private lemma not_two_pow_of_lt_32 {n : ℕ} (hn : n < 32)
    (h0 : n ≠ 1) (h1 : n ≠ 2) (h2 : n ≠ 4) (h3 : n ≠ 8) (h4 : n ≠ 16) :
    ∀ m : ℕ, n ≠ 2 ^ m := fun m hm ↦ by
  rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m by omega with
    rfl | rfl | rfl | rfl | rfl | hm5
  · exact h0 (by simpa using hm)
  · exact h1 (by simpa using hm)
  · exact h2 (by simpa using hm)
  · exact h3 (by simpa using hm)
  · exact h4 (by simpa using hm)
  · have hle : 32 ≤ 2 ^ m := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hm5
    omega

/-- Exact values and sharp bounds for $\Delta_2(n)$ and $\Delta_1(n)$ for every integer
$1 \le n \le 20$. -/
theorem table_deltaHom_two_and_one :
    (deltaHom 2 1 = 1 ∧ deltaHom 1 1 = 1) ∧
    (deltaHom 2 2 = 2 ∧ deltaHom 1 2 = 2) ∧
    (deltaHom 2 3 = 2 ∧ deltaHom 1 3 = 2) ∧
    (deltaHom 2 4 = 4 ∧ deltaHom 1 4 = 4) ∧
    (deltaHom 2 5 = 3 ∧ deltaHom 1 5 = 3) ∧
    (deltaHom 2 6 = 4 ∧ deltaHom 1 6 = 5) ∧
    (deltaHom 2 7 = 4 ∧ deltaHom 1 7 = 4) ∧
    (deltaHom 2 8 = 8 ∧ deltaHom 1 8 = 8) ∧
    (deltaHom 2 9 = 5 ∧ deltaHom 1 9 = 5) ∧
    (deltaHom 2 10 = 6 ∧ deltaHom 1 10 = 8) ∧
    (deltaHom 2 11 = 6 ∧ deltaHom 1 11 = 6) ∧
    (deltaHom 2 12 = 8 ∧ deltaHom 1 12 = 10) ∧
    (deltaHom 2 13 = 7 ∧ deltaHom 1 13 = 7) ∧
    (deltaHom 2 14 = 8 ∧ deltaHom 1 14 = 11) ∧
    (deltaHom 2 15 = 8 ∧ deltaHom 1 15 = 8) ∧
    (deltaHom 2 16 = 16 ∧ deltaHom 1 16 = 16) ∧
    (deltaHom 2 17 = 9 ∧ deltaHom 1 17 = 9) ∧
    (deltaHom 2 18 = 10 ∧ 14 ≤ deltaHom 1 18 ∧ deltaHom 1 18 ≤ 16) ∧
    (deltaHom 2 19 = 10 ∧ deltaHom 1 19 = 10) ∧
    (deltaHom 2 20 = 12 ∧ 16 ≤ deltaHom 1 20 ∧ deltaHom 1 20 ≤ 18) := by
  have r1 : deltaHom 2 1 = 1 ∧ deltaHom 1 1 = 1 := by simpa using table_row_two_pow 0
  have r2 : deltaHom 2 2 = 2 ∧ deltaHom 1 2 = 2 := by simpa using table_row_two_pow 1
  have r3 : deltaHom 2 3 = 2 ∧ deltaHom 1 3 = 2 := table_row_odd 1
  have r4 : deltaHom 2 4 = 4 ∧ deltaHom 1 4 = 4 := by simpa using table_row_two_pow 2
  have r5 : deltaHom 2 5 = 3 ∧ deltaHom 1 5 = 3 := table_row_odd 2
  have r6 : deltaHom 2 6 = 4 ∧ deltaHom 1 6 = 5 := table_row_two_mul_prime (k := 1) (by decide)
  have r7 : deltaHom 2 7 = 4 ∧ deltaHom 1 7 = 4 := table_row_odd 3
  have r8 : deltaHom 2 8 = 8 ∧ deltaHom 1 8 = 8 := by simpa using table_row_two_pow 3
  have r9 : deltaHom 2 9 = 5 ∧ deltaHom 1 9 = 5 := table_row_odd 4
  have r10 : deltaHom 2 10 = 6 ∧ deltaHom 1 10 = 8 := table_row_two_mul_prime (k := 2) (by decide)
  have r11 : deltaHom 2 11 = 6 ∧ deltaHom 1 11 = 6 := table_row_odd 5
  have r12 : deltaHom 2 12 = 8 ∧ deltaHom 1 12 = 10 := by
    have h2 : deltaHom 2 12 = 8 :=
      (deltaHom_two_eq_betaBound (by omega)).trans
        (by simpa using betaBound_eq (n := 12) (m := 2) (k := 1) (by norm_num))
    have hlo : 10 ≤ deltaHom 1 12 := by
      have h := alphaBound_le_deltaHom_one (n := 12) (by omega)
      simpa [show 2 * (2 ^ 1 * (2 * 1 + 1)) = 12 by norm_num] using
        (alphaBound_two_mul (m := 1) (k := 1)).symm.trans_le h
    have hhi : deltaHom 1 12 ≤ 10 :=
      deltaHom_one_le_sub_two (by omega)
        (not_two_pow_of_lt_32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨h2, le_antisymm hhi hlo⟩
  have r13 : deltaHom 2 13 = 7 ∧ deltaHom 1 13 = 7 := table_row_odd 6
  have r14 : deltaHom 2 14 = 8 ∧ deltaHom 1 14 = 11 := table_row_two_mul_prime (k := 3) (by decide)
  have r15 : deltaHom 2 15 = 8 ∧ deltaHom 1 15 = 8 := table_row_odd 7
  have r16 : deltaHom 2 16 = 16 ∧ deltaHom 1 16 = 16 := by simpa using table_row_two_pow 4
  have r17 : deltaHom 2 17 = 9 ∧ deltaHom 1 17 = 9 := table_row_odd 8
  have r18 : deltaHom 2 18 = 10 ∧ 14 ≤ deltaHom 1 18 ∧ deltaHom 1 18 ≤ 16 := by
    have h2 : deltaHom 2 18 = 10 :=
      (deltaHom_two_eq_betaBound (by omega)).trans
        (by simpa using betaBound_eq (n := 18) (m := 1) (k := 4) (by norm_num))
    have hlo : 14 ≤ deltaHom 1 18 := by
      have h := alphaBound_le_deltaHom_one (n := 18) (by omega)
      simpa [show 2 * (2 ^ 0 * (2 * 4 + 1)) = 18 by norm_num] using
        (alphaBound_two_mul (m := 0) (k := 4)).symm.trans_le h
    have hhi : deltaHom 1 18 ≤ 16 :=
      deltaHom_one_le_sub_two (by omega)
        (not_two_pow_of_lt_32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨h2, hlo, hhi⟩
  have r19 : deltaHom 2 19 = 10 ∧ deltaHom 1 19 = 10 := table_row_odd 9
  have r20 : deltaHom 2 20 = 12 ∧ 16 ≤ deltaHom 1 20 ∧ deltaHom 1 20 ≤ 18 := by
    have h2 : deltaHom 2 20 = 12 :=
      (deltaHom_two_eq_betaBound (by omega)).trans
        (by simpa using betaBound_eq (n := 20) (m := 2) (k := 2) (by norm_num))
    have hlo : 16 ≤ deltaHom 1 20 := by
      have h := alphaBound_le_deltaHom_one (n := 20) (by omega)
      simpa [show 2 * (2 ^ 1 * (2 * 2 + 1)) = 20 by norm_num] using
        (alphaBound_two_mul (m := 1) (k := 2)).symm.trans_le h
    have hhi : deltaHom 1 20 ≤ 18 :=
      deltaHom_one_le_sub_two (by omega)
        (not_two_pow_of_lt_32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨h2, hlo, hhi⟩
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩

end SummaryAndTable

end Papers.arxiv_2305_03163

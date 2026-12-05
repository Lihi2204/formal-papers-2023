module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import Papers.arxiv_2305_13766.Canalization

import Mathlib.Tactic

/-!
# Hierarchy and Separation Witnesses (`arXiv:2305.13766`, Sections 2.2–2.3)

Formalizes the examples and separation witnesses from Sections 2.2 and 2.3 of Élisabeth Remy and
Paul Ruet, *From multivalued to Boolean functions: preservation of soft nested canalization*
(`arXiv:2305.13766`), including both `Fin k` and `ZMod k` formulations together with the sharp
bounds on when $\min$, $\max$, coordinate projections, and the identity are multivalued NC:

- **Constant functions**: SNC (hence WNC), never canalizing, never multivalued NC.
- **Binary $\min$ and $\max$**: SNC for all $k \ge 2$, multivalued NC if and only if $k = 2$.
- **Coordinate projections and identity**: SNC for all $k \ge 2$, multivalued NC if and only if
  $k = 2 \land n = 1$.
- **Weak nested canalization**: $\mathrm{SNC} \implies \mathrm{WNC}$ and the
  ternary $3 \times 3$ witness `wncCounterexample` / `wncZModCounterexample` which is WNC yet
  neither SNC nor multivalued NC.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- Section 2.2 examples (lines 238–248): `isSoftlyNestedCanalizingFun_const`,
  `not_isCanalizing_const`, `not_isMultivaluedNC_const`, `constZMod_snc_not_canalizing_not_nc`,
  `minFin`, `maxFin`, `minZMod`, `maxZMod`, `isSoftlyNestedCanalizing_minFin`,
  `isSoftlyNestedCanalizing_maxFin`, `minZMod_snc`, `maxZMod_snc`, `isMultivaluedNC_minFin_iff`,
  `isMultivaluedNC_maxFin_iff`, `minZMod_isMultivaluedNC_iff`, `maxZMod_isMultivaluedNC_iff`,
  `minZMod_two_isMultivaluedNC`, `minZMod_not_isMultivaluedNC_of_three_le`,
  `maxZMod_two_isMultivaluedNC`, `maxZMod_not_isMultivaluedNC_of_three_le`, `projFin`,
  `projZMod`, `idZMod`, `isSoftlyNestedCanalizing_projFin`, `projZMod_snc`, `idZMod_snc`,
  `isMultivaluedNC_projFin_iff`, `projZMod_isMultivaluedNC_iff`, `idZMod_isMultivaluedNC_iff`,
  `projZMod_two_one_isMultivaluedNC`, `projZMod_not_isMultivaluedNC_of_three_le_or_two_le`.
- `\label{sec:wnc}` (lines 250–270): `snc_implies_wnc`, `sncNet_implies_wncNet`,
  `wncCounterexample`, `isWeaklyNestedCanalizing_wncCounterexample`,
  `not_isSoftlyNestedCanalizing_wncCounterexample`, `not_isMultivaluedNC_wncCounterexample`,
  `wncZModCounterexample`, `wncZModCounterexample_wnc`, `wncZModCounterexample_not_snc`,
  `wncZModCounterexample_not_nc`.

## Formalization Notes

1. Section 2.2 (lines 241–245 of `main.tex`, `arXiv:2305.13766`): under the standing assumptions
   $n \ge 1$ and $k \ge 2$, the paper states unconditionally that
   $\min, \max : (\mathbb{Z}/k\mathbb{Z})^2 \to \mathbb{Z}/k\mathbb{Z}$ and
   $\mathrm{id} : (\mathbb{Z}/k\mathbb{Z})^n \to (\mathbb{Z}/k\mathbb{Z})^n$ are not NC. At
   $k = 2$, $\min$ and $\max$ coincide with Boolean $\mathrm{AND}$ and $\mathrm{OR}$ and are NC
   (`minZMod_isMultivaluedNC_iff`, `maxZMod_isMultivaluedNC_iff`), and at $(k, n) = (2, 1)$ the
   identity is NC (`projZMod_isMultivaluedNC_iff`, `idZMod_isMultivaluedNC_iff`). Failure of NC
   holds precisely for $k \ge 3$ (for $\min, \max$) and $k \ge 3 \lor n \ge 2$ (for projections
   and identity).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction

/-! ### Section 2.2: `Fin`-Indexed Separation Witnesses -/

section FinExamples

/-- Constant functions on nonempty finite product domains are SNC. -/
theorem isSoftlyNestedCanalizingFun_const {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) (c : β) :
    IsSoftlyNestedCanalizingFun (fun _ : (i : Fin n) → Fin (k i) ↦ c) :=
  (isSoftlyNestedCanalizingFun_def _).mpr <|
    isSoftlyNestedCanalizing_const (fun i ↦ intRange (k i)) (fun i ↦ intRange_nonempty (hk i)) c

/-- Constant functions on `(Fin n → Fin k)` are never canalizing. -/
theorem not_isCanalizing_const {n k : ℕ} (c : Fin k) :
    ¬ IsCanalizing (fun _ : Fin n → Fin k ↦ c) := by
  rw [isCanalizing_iff]
  rintro ⟨i, a, b, h1, ⟨x, _, hne⟩⟩
  exact hne (h1 (Function.update x i a) (by simp))

/-- Constant functions on `(Fin n → Fin k)` are never multivalued NC. -/
theorem not_isMultivaluedNC_const {n k : ℕ} (hn : 0 < n) (c : Fin k) :
    ¬ IsMultivaluedNC hn (fun _ : Fin n → Fin k ↦ c) := by
  rw [isMultivaluedNC_iff]
  rintro ⟨σ, A, d, hseg, hne, heval⟩
  have hnon := fun j ↦ isSegment_compl_nonempty (hseg j)
  let u : Fin n → Fin k := fun j ↦ (hnon j).choose
  have hu : ∀ j, u j ∉ A j := fun j ↦ (hnon j).choose_spec
  let x₁ : Fin n → Fin k := fun i ↦ u (σ.symm i)
  have hc_last : c = d ⟨n, by omega⟩ := (heval x₁).2 fun j ↦ by
    simpa [x₁] using hu j
  let r_last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨a_last, ha_last⟩ := (hseg r_last).1
  let x₂ : Fin n → Fin k := Function.update x₁ (σ r_last) a_last
  have hc_prev : c = d r_last.castSucc := by
    refine (heval x₂).1 r_last (fun j hj ↦ ?_) ?_
    · have hσ : σ j ≠ σ r_last := fun h ↦ absurd (σ.injective h) hj.ne
      simpa [x₂, x₁, Function.update_of_ne hσ] using hu j
    · simpa [x₂] using ha_last
  exact hne (hc_prev.symm.trans hc_last)

/-- Binary minimum `min (x 0) (x 1)` on `Fin 2 → Fin k`. -/
def minFin {k : ℕ} (x : Fin 2 → Fin k) : Fin k :=
  min (x 0) (x 1)

/-- Definitional unfolding of `minFin`. -/
lemma minFin_def {k : ℕ} (x : Fin 2 → Fin k) :
    minFin x = min (x 0) (x 1) :=
  rfl

/-- Evaluation of `minFin`. -/
@[simp, grind =]
lemma minFin_apply {k : ℕ} (x : Fin 2 → Fin k) :
    minFin x = min (x 0) (x 1) :=
  rfl

/-- Binary maximum `max (x 0) (x 1)` on `Fin 2 → Fin k`. -/
def maxFin {k : ℕ} (x : Fin 2 → Fin k) : Fin k :=
  max (x 0) (x 1)

/-- Definitional unfolding of `maxFin`. -/
lemma maxFin_def {k : ℕ} (x : Fin 2 → Fin k) :
    maxFin x = max (x 0) (x 1) :=
  rfl

/-- Evaluation of `maxFin`. -/
@[simp, grind =]
lemma maxFin_apply {k : ℕ} (x : Fin 2 → Fin k) :
    maxFin x = max (x 0) (x 1) :=
  rfl

private lemma isSoftlyNestedCanalizing_min_box :
    ∀ (m : ℕ) (s : Finset ℤ), s.Nonempty → s.card = m →
      IsSoftlyNestedCanalizing (fun _ : Fin 2 ↦ s) (fun x ↦ min (x 0).1 (x 1).1)
  | 0, s, hs, hm => by
      have hcard := hs.card_pos
      omega
  | 1, s, hs, hm => by
      refine .base (fun _ ↦ s) _ (fun _ ↦ hs) ?_
      rw [card_domain]
      simp [hm]
  | m + 2, s, hs, hm => by
      let Ω₀ : Fin 2 → Finset ℤ := fun _ ↦ s
      let a := s.min' hs
      have ha : a ∈ s := Finset.min'_mem _ hs
      have hgt0 : 1 < Fintype.card (Domain Ω₀) := by
        rw [card_domain]
        simp [Ω₀, hm]
      have h2_0 : 2 ≤ (Ω₀ 0).card := by simp [Ω₀, hm]
      refine .step Ω₀ (fun x ↦ min (x 0).1 (x 1).1) (fun _ ↦ hs) hgt0 0 h2_0 a ha
        (Or.inl rfl) a (fun x hx ↦ ?_) ?_
      · have hle : a ≤ (x 1).1 := Finset.min'_le _ _ (x 1).2
        simp [hx, min_eq_left hle]
      · let Ω₁ := restrictDomain Ω₀ 0 a
        have hΩ₁ : ∀ j, (Ω₁ j).Nonempty := restrictDomain_nonempty (fun _ ↦ hs) h2_0 a
        have hΩ₁_1 : Ω₁ 1 = s := by
          dsimp only [Ω₁, Ω₀]
          exact restrictDomain_of_ne _ one_ne_zero a
        have h2_1 : 2 ≤ (Ω₁ 1).card := by
          rw [hΩ₁_1]
          omega
        have hgt1 : 1 < Fintype.card (Domain Ω₁) :=
          (one_lt_card_domain_iff Ω₁ hΩ₁).mpr ⟨1, h2_1⟩
        have ha₁ : a ∈ Ω₁ 1 := hΩ₁_1 ▸ ha
        have hmin₁ : a = (Ω₁ 1).min' (hΩ₁ 1) := by
          simp [hΩ₁_1, a]
        refine .step Ω₁ (restrictFun Ω₀ 0 a (fun x ↦ min (x 0).1 (x 1).1)) hΩ₁ hgt1 1
          h2_1 a ha₁ (Or.inl hmin₁) a (fun x hx ↦ ?_) ?_
        · have hle : a ≤ (x 0).1 :=
            Finset.min'_le _ _ (restrictDomain_subset Ω₀ 0 a 0 (x 0).2)
          simp [restrictFun_apply, hx, min_eq_right hle]
        · let Ω₂ := restrictDomain Ω₁ 1 a
          have hΩ₂_eq : Ω₂ = fun _ : Fin 2 ↦ s.erase a := by
            ext j z
            fin_cases j
            · simp [Ω₂, Ω₁, restrictDomain_same, Ω₀]
            · simp [Ω₂, restrictDomain_same, hΩ₁_1]
          have hs' : (s.erase a).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
            omega
          have hm' : (s.erase a).card = m + 1 := by
            rw [Finset.card_erase_of_mem ha, hm]
            omega
          have hih := isSoftlyNestedCanalizing_min_box (m + 1) (s.erase a) hs' hm'
          refine hih.congr_domain hΩ₂_eq.symm fun x₁ x₂ hx ↦ ?_
          simp [restrictFun_apply, hx 0, hx 1]

private lemma isSoftlyNestedCanalizing_max_box :
    ∀ (m : ℕ) (s : Finset ℤ), s.Nonempty → s.card = m →
      IsSoftlyNestedCanalizing (fun _ : Fin 2 ↦ s) (fun x ↦ max (x 0).1 (x 1).1)
  | 0, s, hs, hm => by
      have hcard := hs.card_pos
      omega
  | 1, s, hs, hm => by
      refine .base (fun _ ↦ s) _ (fun _ ↦ hs) ?_
      rw [card_domain]
      simp [hm]
  | m + 2, s, hs, hm => by
      let Ω₀ : Fin 2 → Finset ℤ := fun _ ↦ s
      let a := s.max' hs
      have ha : a ∈ s := Finset.max'_mem _ hs
      have hgt0 : 1 < Fintype.card (Domain Ω₀) := by
        rw [card_domain]
        simp [Ω₀, hm]
      have h2_0 : 2 ≤ (Ω₀ 0).card := by simp [Ω₀, hm]
      refine .step Ω₀ (fun x ↦ max (x 0).1 (x 1).1) (fun _ ↦ hs) hgt0 0 h2_0 a ha
        (Or.inr rfl) a (fun x hx ↦ ?_) ?_
      · have hle : (x 1).1 ≤ a := Finset.le_max' _ _ (x 1).2
        simp [hx, max_eq_left hle]
      · let Ω₁ := restrictDomain Ω₀ 0 a
        have hΩ₁ : ∀ j, (Ω₁ j).Nonempty := restrictDomain_nonempty (fun _ ↦ hs) h2_0 a
        have hΩ₁_1 : Ω₁ 1 = s := by
          dsimp only [Ω₁, Ω₀]
          exact restrictDomain_of_ne _ one_ne_zero a
        have h2_1 : 2 ≤ (Ω₁ 1).card := by
          rw [hΩ₁_1]
          omega
        have hgt1 : 1 < Fintype.card (Domain Ω₁) :=
          (one_lt_card_domain_iff Ω₁ hΩ₁).mpr ⟨1, h2_1⟩
        have ha₁ : a ∈ Ω₁ 1 := hΩ₁_1 ▸ ha
        have hmax₁ : a = (Ω₁ 1).max' (hΩ₁ 1) := by
          simp [hΩ₁_1, a]
        refine .step Ω₁ (restrictFun Ω₀ 0 a (fun x ↦ max (x 0).1 (x 1).1)) hΩ₁ hgt1 1
          h2_1 a ha₁ (Or.inr hmax₁) a (fun x hx ↦ ?_) ?_
        · have hle : (x 0).1 ≤ a :=
            Finset.le_max' _ _ (restrictDomain_subset Ω₀ 0 a 0 (x 0).2)
          simp [restrictFun_apply, hx, max_eq_right hle]
        · let Ω₂ := restrictDomain Ω₁ 1 a
          have hΩ₂_eq : Ω₂ = fun _ : Fin 2 ↦ s.erase a := by
            ext j z
            fin_cases j
            · simp [Ω₂, Ω₁, restrictDomain_same, Ω₀]
            · simp [Ω₂, restrictDomain_same, hΩ₁_1]
          have hs' : (s.erase a).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
            omega
          have hm' : (s.erase a).card = m + 1 := by
            rw [Finset.card_erase_of_mem ha, hm]
            omega
          have hih := isSoftlyNestedCanalizing_max_box (m + 1) (s.erase a) hs' hm'
          refine hih.congr_domain hΩ₂_eq.symm fun x₁ x₂ hx ↦ ?_
          simp [restrictFun_apply, hx 0, hx 1]

/-- `minFin` is SNC for every $k > 0$. -/
theorem isSoftlyNestedCanalizing_minFin {k : ℕ} (hk : 0 < k) :
    IsSoftlyNestedCanalizingFun (minFin (k := k)) := by
  have h := isSoftlyNestedCanalizing_min_box k (intRange k) (intRange_nonempty hk)
    (card_intRange k)
  let g : ℤ → Fin k := fun z ↦ if hz : z.toNat < k then ⟨z.toNat, hz⟩ else ⟨0, hk⟩
  refine (isSoftlyNestedCanalizingFun_def _).mpr <| (h.comp g).of_fun_eq fun x ↦ ?_
  ext
  have h0 := mem_intRange_iff.mp (x 0).2
  have h1 := mem_intRange_iff.mp (x 1).2
  have hmin : (min (x 0).1 (x 1).1).toNat < k := by omega
  simp only [Function.comp_apply, g, hmin, ↓reduceDIte, liftFun_apply, minFin_apply, Fin.val_min,
    finEquivIntRange_symm_apply]
  omega

/-- `maxFin` is SNC for every $k > 0$. -/
theorem isSoftlyNestedCanalizing_maxFin {k : ℕ} (hk : 0 < k) :
    IsSoftlyNestedCanalizingFun (maxFin (k := k)) := by
  have h := isSoftlyNestedCanalizing_max_box k (intRange k) (intRange_nonempty hk)
    (card_intRange k)
  let g : ℤ → Fin k := fun z ↦ if hz : z.toNat < k then ⟨z.toNat, hz⟩ else ⟨0, hk⟩
  refine (isSoftlyNestedCanalizingFun_def _).mpr <| (h.comp g).of_fun_eq fun x ↦ ?_
  ext
  have h0 := mem_intRange_iff.mp (x 0).2
  have h1 := mem_intRange_iff.mp (x 1).2
  have hmax : (max (x 0).1 (x 1).1).toNat < k := by omega
  simp only [Function.comp_apply, g, hmax, ↓reduceDIte, liftFun_apply, maxFin_apply, Fin.val_max,
    finEquivIntRange_symm_apply]
  omega

/-- For $2 \le k$, `minFin` is multivalued NC if and only if $k = 2$. -/
theorem isMultivaluedNC_minFin_iff {k : ℕ} (hk : 2 ≤ k) :
    IsMultivaluedNC Nat.zero_lt_two (minFin (k := k)) ↔ k = 2 := by
  refine ⟨fun hnc ↦ ?_, fun hk2 ↦ ?_⟩
  · by_contra hne
    have hk3 : 3 ≤ k := by omega
    have hcard := hnc.isMixedNC.card_image_fiber_le_two (fun _ : Fin 2 ↦ ⟨k - 1, by omega⟩) 0
    have himg : Finset.univ.image
        (fun y : Fin k ↦ minFin (Function.update (fun _ : Fin 2 ↦ ⟨k - 1, by omega⟩) 0 y)) =
          Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      refine ⟨y, ?_⟩
      simp only [minFin_apply, Function.update_self, Function.update_of_ne one_ne_zero]
      exact min_eq_left (Fin.le_def.mpr (by dsimp; omega))
    rw [himg, Finset.card_fin] at hcard
    omega
  · subst hk2
    rw [isMultivaluedNC_iff]
    refine ⟨Equiv.refl _, fun _ ↦ {0}, ![0, 0, 1], ?_, by decide, fun x ↦ ⟨?_, ?_⟩⟩
    · intro j
      dsimp only
      refine ⟨⟨0, by simp⟩, by decide, Or.inl ⟨0, by ext y; fin_cases y <;> simp⟩⟩
    · intro r _ hcur
      fin_cases r
      · simp_all [minFin]
      · simp_all [minFin]
    · intro hall
      have h0 : x 0 = 1 := by
        have h : x 0 ∉ ({0} : Finset (Fin 2)) := hall 0
        exact Fin.ext (by have := (x 0).2; simp only [Finset.mem_singleton] at h; omega)
      have h1 : x 1 = 1 := by
        have h : x 1 ∉ ({0} : Finset (Fin 2)) := hall 1
        exact Fin.ext (by have := (x 1).2; simp only [Finset.mem_singleton] at h; omega)
      rw [minFin_apply, h0, h1]
      decide

/-- For $2 \le k$, `maxFin` is multivalued NC if and only if $k = 2$. -/
theorem isMultivaluedNC_maxFin_iff {k : ℕ} (hk : 2 ≤ k) :
    IsMultivaluedNC Nat.zero_lt_two (maxFin (k := k)) ↔ k = 2 := by
  refine ⟨fun hnc ↦ ?_, fun hk2 ↦ ?_⟩
  · by_contra hne
    have hk3 : 3 ≤ k := by omega
    let z0 : Fin k := ⟨0, by omega⟩
    have hcard := hnc.isMixedNC.card_image_fiber_le_two (fun _ : Fin 2 ↦ z0) 0
    have himg : Finset.univ.image
        (fun y : Fin k ↦ maxFin (Function.update (fun _ : Fin 2 ↦ z0) 0 y)) =
          Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      refine ⟨y, ?_⟩
      simp only [maxFin_apply, Function.update_self, Function.update_of_ne one_ne_zero]
      exact max_eq_left (Fin.le_def.mpr (by simp [z0]))
    rw [himg, Finset.card_fin] at hcard
    omega
  · subst hk2
    rw [isMultivaluedNC_iff]
    refine ⟨Equiv.refl _, fun _ ↦ {1}, ![1, 1, 0], ?_, by decide, fun x ↦ ⟨?_, ?_⟩⟩
    · intro j
      dsimp only
      refine ⟨⟨1, by simp⟩, by decide, Or.inr ⟨1, by ext y; fin_cases y <;> simp⟩⟩
    · intro r _ hcur
      fin_cases r
      · simp only [Equiv.refl_apply, Finset.mem_singleton] at hcur
        have h0 : x 0 = 1 := by simpa using hcur
        rw [maxFin_apply, h0]
        exact max_eq_left (Fin.le_def.mpr (by have := (x 1).2; simp; omega))
      · simp only [Equiv.refl_apply, Finset.mem_singleton] at hcur
        have h1 : x 1 = 1 := by simpa using hcur
        rw [maxFin_apply, h1]
        exact max_eq_right (Fin.le_def.mpr (by have := (x 0).2; simp; omega))
    · intro hall
      have h0 : x 0 = 0 := by
        have h : x 0 ∉ ({1} : Finset (Fin 2)) := hall 0
        exact Fin.ext (by have := (x 0).2; simp only [Finset.mem_singleton] at h; omega)
      have h1 : x 1 = 0 := by
        have h : x 1 ∉ ({1} : Finset (Fin 2)) := hall 1
        exact Fin.ext (by have := (x 1).2; simp only [Finset.mem_singleton] at h; omega)
      rw [maxFin_apply, h0, h1]
      decide

/-- Coordinate projection `x ↦ x i₀` on `Fin n → Fin k`. -/
def projFin {n k : ℕ} (i₀ : Fin n) (x : Fin n → Fin k) : Fin k :=
  x i₀

/-- Definitional unfolding of `projFin`. -/
lemma projFin_def {n k : ℕ} (i₀ : Fin n) (x : Fin n → Fin k) :
    projFin i₀ x = x i₀ :=
  rfl

/-- Evaluation of `projFin`. -/
@[simp, grind =]
lemma projFin_apply {n k : ℕ} (i₀ : Fin n) (x : Fin n → Fin k) :
    projFin i₀ x = x i₀ :=
  rfl

private lemma isSoftlyNestedCanalizing_proj_box {n : ℕ} (i₀ : Fin n) :
    ∀ (N : ℕ) (Ω : Fin n → Finset ℤ), (∀ j, (Ω j).Nonempty) →
      Fintype.card (Domain Ω) = N → IsSoftlyNestedCanalizing Ω (fun x ↦ (x i₀).1)
  | N, Ω, hΩ, hN => by
      by_cases h1 : Fintype.card (Domain Ω) = 1
      · exact .base Ω (fun x ↦ (x i₀).1) hΩ h1
      · have hgt : 1 < Fintype.card (Domain Ω) := one_lt_card_domain_of_nonempty hΩ h1
        by_cases hi₀ : 2 ≤ (Ω i₀).card
        · let a := (Ω i₀).min' (hΩ i₀)
          have ha : a ∈ Ω i₀ := Finset.min'_mem _ (hΩ i₀)
          refine .step Ω (fun x ↦ (x i₀).1) hΩ hgt i₀ hi₀ a ha (Or.inl rfl) a
            (fun x hx ↦ hx) ?_
          have hih := isSoftlyNestedCanalizing_proj_box i₀
            (Fintype.card (Domain (restrictDomain Ω i₀ a)))
            (restrictDomain Ω i₀ a) (restrictDomain_nonempty hΩ hi₀ a) rfl
          exact hih.of_fun_eq fun _ ↦ rfl
        · have hcard1 : (Ω i₀).card = 1 := by
            have hpos := (hΩ i₀).card_pos
            omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
          have hconst : (fun x : Domain Ω ↦ (x i₀).1) = fun _ ↦ u := by
            ext x
            have hx : (x i₀).1 ∈ ({u} : Finset ℤ) := hu ▸ (x i₀).2
            exact Finset.mem_singleton.mp hx
          rw [hconst]
          exact isSoftlyNestedCanalizing_const Ω hΩ u
termination_by N => N
decreasing_by
  subst hN
  exact card_domain_restrict_lt hΩ a ha

/-- Every coordinate projection `projFin i₀` is SNC for $k > 0$. -/
theorem isSoftlyNestedCanalizing_projFin {n k : ℕ} (hk : 0 < k) (i₀ : Fin n) :
    IsSoftlyNestedCanalizingFun (projFin (n := n) (k := k) i₀) := by
  have h := isSoftlyNestedCanalizing_proj_box i₀ _ (fun _ : Fin n ↦ intRange k)
    (fun _ ↦ intRange_nonempty hk) rfl
  let g : ℤ → Fin k := fun z ↦ if hz : z.toNat < k then ⟨z.toNat, hz⟩ else ⟨0, hk⟩
  refine (isSoftlyNestedCanalizingFun_def _).mpr <| (h.comp g).of_fun_eq fun x ↦ ?_
  ext
  have hlt : (x i₀).1.toNat < k := by
    have hmem := (mem_intRange_iff.mp (x i₀).2).2
    omega
  simp [g, hlt, liftFun_apply]

/-- For $2 \le k$ and $0 < n$, `projFin i₀` is multivalued NC if and only if
$k = 2 \land n = 1$. -/
theorem isMultivaluedNC_projFin_iff {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (i₀ : Fin n) :
    IsMultivaluedNC hn (projFin (n := n) (k := k) i₀) ↔ k = 2 ∧ n = 1 := by
  refine ⟨fun hnc ↦ ?_, fun ⟨hk2, hn1⟩ ↦ ?_⟩
  · have hk2 : k = 2 := by
      by_contra hne
      have hk3 : 3 ≤ k := by omega
      let z0 : Fin k := ⟨0, by omega⟩
      have hcard := hnc.isMixedNC.card_image_fiber_le_two (fun _ : Fin n ↦ z0) i₀
      have himg : Finset.univ.image
          (fun y : Fin k ↦ projFin i₀ (Function.update (fun _ : Fin n ↦ z0) i₀ y)) =
            Finset.univ := by
        ext y
        simp
      rw [himg, Finset.card_fin] at hcard
      omega
    refine ⟨hk2, ?_⟩
    by_contra hn1
    have hn2 : 2 ≤ n := by omega
    rw [isMultivaluedNC_iff] at hnc
    obtain ⟨σ, A, c, hseg, hne_c, heval⟩ := hnc
    let r₀ := σ.symm i₀
    let r_last : Fin n := ⟨n - 1, by omega⟩
    let z0n : Fin n := ⟨0, hn⟩
    let z0k : Fin k := ⟨0, by omega⟩
    let z1k : Fin k := ⟨1, by omega⟩
    by_cases hr : r₀ = r_last
    · have h0lt : z0n < r₀ := by
        rw [hr]
        exact Fin.mk_lt_mk.mpr (by omega)
      have hσ0 : σ z0n ≠ i₀ := fun h ↦
        absurd (σ.injective (h.trans (σ.apply_symm_apply i₀).symm)) h0lt.ne
      obtain ⟨a₀, ha₀⟩ := (hseg z0n).1
      let x₀ : Fin n → Fin k := fun j ↦ if j = σ z0n then a₀ else z0k
      let x₁ : Fin n → Fin k := Function.update x₀ i₀ z1k
      have hx₀ : projFin i₀ x₀ = c z0n.castSucc :=
        (heval x₀).1 z0n (fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)) (by simp [x₀, ha₀])
      have hx₁ : projFin i₀ x₁ = c z0n.castSucc :=
        (heval x₁).1 z0n (fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)) (by
          simp [x₁, x₀, Function.update_of_ne hσ0, ha₀])
      have hval : (x₀ i₀).1 = (x₁ i₀).1 := congrArg Fin.val (hx₀.trans hx₁.symm)
      have h0eq1 : (0 : ℕ) = 1 := by
        simp [x₀, x₁, z0k, z1k, hσ0.symm] at hval
      omega
    · have hnon := fun j ↦ isSegment_compl_nonempty (hseg j)
      let u : Fin n → Fin k := fun j ↦ (hnon j).choose
      have hu : ∀ j, u j ∉ A j := fun j ↦ (hnon j).choose_spec
      let x₁ : Fin n → Fin k := fun i ↦ u (σ.symm i)
      have h1 : projFin i₀ x₁ = c ⟨n, by omega⟩ := (heval x₁).2 fun j ↦ by
        simpa [x₁] using hu j
      obtain ⟨a_last, ha_last⟩ := (hseg r_last).1
      let x₂ : Fin n → Fin k := Function.update x₁ (σ r_last) a_last
      have h2 : projFin i₀ x₂ = c r_last.castSucc := by
        refine (heval x₂).1 r_last (fun j hj ↦ ?_) ?_
        · have hσ : σ j ≠ σ r_last := fun h ↦ absurd (σ.injective h) hj.ne
          simpa [x₂, x₁, Function.update_of_ne hσ] using hu j
        · simpa [x₂] using ha_last
      have hσ_ne : σ r_last ≠ i₀ := fun h ↦ hr ((σ.symm_apply_apply r_last).symm.trans
        (congrArg σ.symm h)).symm
      have heq_x : projFin i₀ x₁ = projFin i₀ x₂ := by
        simp [projFin, x₂, Function.update_of_ne hσ_ne.symm]
      exact hne_c ((h2.symm.trans heq_x.symm).trans h1)
  · subst hk2
    subst hn1
    have hi₀ : i₀ = 0 := Subsingleton.elim i₀ 0
    subst hi₀
    rw [isMultivaluedNC_iff]
    refine ⟨Equiv.refl _, fun _ ↦ {0}, ![0, 1], ?_, by simp, fun x ↦ ⟨?_, ?_⟩⟩
    · intro j
      dsimp only
      refine ⟨⟨0, by simp⟩, by decide, Or.inl ⟨0, by ext y; fin_cases y <;> simp⟩⟩
    · intro r _ hcur
      fin_cases r
      simp_all [projFin]
    · intro hall
      have hx0 : x 0 = 1 := by
        have h : x 0 ∉ ({0} : Finset (Fin 2)) := hall 0
        exact Fin.ext (by have := (x 0).2; simp only [Finset.mem_singleton] at h; omega)
      rw [projFin_apply, hx0]
      decide

end FinExamples

/-! ### Section 2.2: `ZMod`-Indexed Separation Witnesses -/

section ZModExamples

/-- Constant functions on `(Fin n → ZMod k)` ($n > 0$, $k \ge 2$) are SNC, not canalizing, and not
multivalued NC. -/
theorem constZMod_snc_not_canalizing_not_nc {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (c : ZMod k) :
    IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
        (@liftZModFun n k ⟨by omega⟩ _ (fun _ ↦ c : (Fin n → ZMod k) → ZMod k)) ∧
      ¬ IsCanalizing (@zmodFunToFin n k ⟨by omega⟩ (fun _ ↦ c : (Fin n → ZMod k) → ZMod k)) ∧
      ¬ IsMultivaluedNC hn
        (@zmodFunToFin n k ⟨by omega⟩ (fun _ ↦ c : (Fin n → ZMod k) → ZMod k)) := by
  have : NeZero k := ⟨by omega⟩
  have hconst : IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
      (liftZModFun (fun _ : Fin n → ZMod k ↦ c)) := by
    refine (isSoftlyNestedCanalizing_const (fun _ ↦ intRange k)
      (fun _ ↦ intRange_nonempty (by omega)) c).of_fun_eq fun x ↦ ?_
    exact (liftZModFun_apply (fun _ : Fin n → ZMod k ↦ c) x).symm
  have hfin : zmodFunToFin (fun _ : Fin n → ZMod k ↦ c) =
      fun _ : Fin n → Fin k ↦ (ZMod.finEquiv k).symm c := by
    funext x
    exact zmodFunToFin_apply (fun _ : Fin n → ZMod k ↦ c) x
  refine ⟨hconst, ?_, ?_⟩
  · rw [hfin]
    exact not_isCanalizing_const ((ZMod.finEquiv k).symm c)
  · rw [hfin]
    exact not_isMultivaluedNC_const hn ((ZMod.finEquiv k).symm c)

/-- Binary minimum on `Fin 2 → ZMod k`, ordered via `(ZMod.finEquiv k).symm`. -/
def minZMod {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) : ZMod k :=
  ZMod.finEquiv k (min ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1)))

/-- Definitional unfolding of `minZMod`. -/
lemma minZMod_def {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) :
    minZMod x =
      ZMod.finEquiv k (min ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1))) :=
  rfl

@[simp, grind =]
lemma minZMod_apply {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) :
    minZMod x =
      ZMod.finEquiv k (min ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1))) :=
  rfl

/-- Transporting `minZMod` along `ZMod.finEquiv` recovers `minFin`. -/
lemma zmodFunToFin_minZMod {k : ℕ} [NeZero k] :
    zmodFunToFin (minZMod (k := k)) = minFin := by
  ext x
  simp [zmodFunToFin_apply, minZMod_apply, minFin_apply]

/-- Binary maximum on `Fin 2 → ZMod k`, ordered via `(ZMod.finEquiv k).symm`. -/
def maxZMod {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) : ZMod k :=
  ZMod.finEquiv k (max ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1)))

/-- Definitional unfolding of `maxZMod`. -/
lemma maxZMod_def {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) :
    maxZMod x =
      ZMod.finEquiv k (max ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1))) :=
  rfl

@[simp, grind =]
lemma maxZMod_apply {k : ℕ} [NeZero k] (x : Fin 2 → ZMod k) :
    maxZMod x =
      ZMod.finEquiv k (max ((ZMod.finEquiv k).symm (x 0)) ((ZMod.finEquiv k).symm (x 1))) :=
  rfl

/-- Transporting `maxZMod` along `ZMod.finEquiv` recovers `maxFin`. -/
lemma zmodFunToFin_maxZMod {k : ℕ} [NeZero k] :
    zmodFunToFin (maxZMod (k := k)) = maxFin := by
  ext x
  simp [zmodFunToFin_apply, maxZMod_apply, maxFin_apply]

/-- `minZMod` is SNC for every $k \ge 2$. -/
theorem minZMod_snc {k : ℕ} (hk : 2 ≤ k) :
    IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
      (@liftZModFun 2 k ⟨by omega⟩ _ (@minZMod k ⟨by omega⟩)) := by
  have : NeZero k := ⟨by omega⟩
  have hsnc := ((isSoftlyNestedCanalizingFun_def _).mp
    (isSoftlyNestedCanalizing_minFin (k := k) (by omega))).comp (ZMod.finEquiv k)
  refine hsnc.of_fun_eq fun x ↦ ?_
  simp [Function.comp_apply, liftFun_apply, minFin_apply, liftZModFun_apply, minZMod_apply]

/-- `maxZMod` is SNC for every $k \ge 2$. -/
theorem maxZMod_snc {k : ℕ} (hk : 2 ≤ k) :
    IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
      (@liftZModFun 2 k ⟨by omega⟩ _ (@maxZMod k ⟨by omega⟩)) := by
  have : NeZero k := ⟨by omega⟩
  have hsnc := ((isSoftlyNestedCanalizingFun_def _).mp
    (isSoftlyNestedCanalizing_maxFin (k := k) (by omega))).comp (ZMod.finEquiv k)
  refine hsnc.of_fun_eq fun x ↦ ?_
  simp [Function.comp_apply, liftFun_apply, maxFin_apply, liftZModFun_apply, maxZMod_apply]

/-- For $k \ge 2$, `minZMod` is multivalued NC if and only if $k = 2$. -/
theorem minZMod_isMultivaluedNC_iff {k : ℕ} (hk : 2 ≤ k) :
    IsMultivaluedNC Nat.zero_lt_two (@zmodFunToFin 2 k ⟨by omega⟩ (@minZMod k ⟨by omega⟩)) ↔
      k = 2 := by
  have : NeZero k := ⟨by omega⟩
  rw [zmodFunToFin_minZMod]
  exact isMultivaluedNC_minFin_iff hk

/-- For $k \ge 2$, `maxZMod` is multivalued NC if and only if $k = 2$. -/
theorem maxZMod_isMultivaluedNC_iff {k : ℕ} (hk : 2 ≤ k) :
    IsMultivaluedNC Nat.zero_lt_two (@zmodFunToFin 2 k ⟨by omega⟩ (@maxZMod k ⟨by omega⟩)) ↔
      k = 2 := by
  have : NeZero k := ⟨by omega⟩
  rw [zmodFunToFin_maxZMod]
  exact isMultivaluedNC_maxFin_iff hk

/-- At $k = 2$, `minZMod` is multivalued NC (Boolean conjunction). -/
theorem minZMod_two_isMultivaluedNC :
    IsMultivaluedNC Nat.zero_lt_two (zmodFunToFin (minZMod (k := 2))) :=
  (minZMod_isMultivaluedNC_iff (k := 2) (by decide)).mpr rfl

/-- For every $k \ge 3$, `minZMod` is not multivalued NC. -/
theorem minZMod_not_isMultivaluedNC_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsMultivaluedNC Nat.zero_lt_two (@zmodFunToFin 2 k ⟨by omega⟩ (@minZMod k ⟨by omega⟩)) := by
  intro hnc
  have hk2 := (minZMod_isMultivaluedNC_iff (k := k) (by omega)).mp hnc
  omega

/-- At $k = 2$, `maxZMod` is multivalued NC (Boolean disjunction). -/
theorem maxZMod_two_isMultivaluedNC :
    IsMultivaluedNC Nat.zero_lt_two (zmodFunToFin (maxZMod (k := 2))) :=
  (maxZMod_isMultivaluedNC_iff (k := 2) (by decide)).mpr rfl

/-- For every $k \ge 3$, `maxZMod` is not multivalued NC. -/
theorem maxZMod_not_isMultivaluedNC_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsMultivaluedNC Nat.zero_lt_two (@zmodFunToFin 2 k ⟨by omega⟩ (@maxZMod k ⟨by omega⟩)) := by
  intro hnc
  have hk2 := (maxZMod_isMultivaluedNC_iff (k := k) (by omega)).mp hnc
  omega

/-- Coordinate projection `x ↦ x i₀` on `Fin n → ZMod k`. -/
def projZMod {n k : ℕ} (i₀ : Fin n) (x : Fin n → ZMod k) : ZMod k :=
  x i₀

/-- Definitional unfolding of `projZMod`. -/
lemma projZMod_def {n k : ℕ} (i₀ : Fin n) (x : Fin n → ZMod k) :
    projZMod i₀ x = x i₀ :=
  rfl

@[simp, grind =]
lemma projZMod_apply {n k : ℕ} (i₀ : Fin n) (x : Fin n → ZMod k) :
    projZMod i₀ x = x i₀ :=
  rfl

/-- Transporting `projZMod i₀` along `ZMod.finEquiv` recovers `projFin i₀`. -/
lemma zmodFunToFin_projZMod {n k : ℕ} [NeZero k] (i₀ : Fin n) :
    zmodFunToFin (projZMod (n := n) (k := k) i₀) = projFin i₀ := by
  ext x
  simp [zmodFunToFin_apply, projZMod_apply, projFin_apply]

/-- Identity network `x ↦ x` on `Fin n → ZMod k`. -/
def idZMod {n k : ℕ} (x : Fin n → ZMod k) : Fin n → ZMod k :=
  x

/-- Definitional unfolding of `idZMod`. -/
lemma idZMod_def {n k : ℕ} (x : Fin n → ZMod k) :
    idZMod x = x :=
  rfl

@[simp, grind =]
lemma idZMod_apply {n k : ℕ} (x : Fin n → ZMod k) :
    idZMod x = x :=
  rfl

/-- Every coordinate projection `projZMod i₀` is SNC for $k \ge 2$. -/
theorem projZMod_snc {n k : ℕ} (hk : 2 ≤ k) (i₀ : Fin n) :
    IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
      (@liftZModFun n k ⟨by omega⟩ _ (projZMod (n := n) (k := k) i₀)) := by
  have : NeZero k := ⟨by omega⟩
  have hsnc := ((isSoftlyNestedCanalizingFun_def _).mp
    (isSoftlyNestedCanalizing_projFin (n := n) (k := k) (by omega) i₀)).comp (ZMod.finEquiv k)
  refine hsnc.of_fun_eq fun x ↦ ?_
  simp [Function.comp_apply, liftFun_apply, projFin_apply, liftZModFun_apply, projZMod_apply]

/-- Every coordinate component of `idZMod` is SNC for $k \ge 2$, and the transported identity
network on `Fin n → Fin k` is SNC. -/
theorem idZMod_snc {n k : ℕ} (hk : 2 ≤ k) :
    IsSoftlyNestedCanalizingNet (fun x : Fin n → Fin k ↦ x) ∧
      ∀ i₀ : Fin n, IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
        (@liftZModFun n k ⟨by omega⟩ _ (fun x ↦ idZMod (n := n) (k := k) x i₀)) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨(isSoftlyNestedCanalizingNet_def _).mpr fun i₀ ↦ ?_, fun i₀ ↦ ?_⟩
  · exact isSoftlyNestedCanalizing_projFin (n := n) (k := k) (by omega) i₀
  · exact (projZMod_snc hk i₀).of_fun_eq fun x ↦ by
      simp [liftZModFun_apply, projZMod_apply, idZMod_apply]

/-- For $n > 0$ and $k \ge 2$, `projZMod i₀` is multivalued NC if and only if
$k = 2 \land n = 1$. -/
theorem projZMod_isMultivaluedNC_iff {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (i₀ : Fin n) :
    IsMultivaluedNC hn (@zmodFunToFin n k ⟨by omega⟩ (projZMod (n := n) (k := k) i₀)) ↔
      k = 2 ∧ n = 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [zmodFunToFin_projZMod]
  exact isMultivaluedNC_projFin_iff hk hn i₀

/-- For $n > 0$ and $k \ge 2$, the identity network `idZMod` is multivalued NC if and only if
$k = 2 \land n = 1$. -/
theorem idZMod_isMultivaluedNC_iff {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (∀ i₀ : Fin n, IsMultivaluedNC hn (@zmodFunToFin n k ⟨by omega⟩ (fun x ↦ idZMod x i₀))) ↔
      k = 2 ∧ n = 1 := by
  have : NeZero k := ⟨by omega⟩
  have h0 : Fin n := ⟨0, hn⟩
  refine ⟨fun h ↦ (projZMod_isMultivaluedNC_iff hn hk h0).mp (by
    have hh := h h0
    have heq : zmodFunToFin (projZMod (n := n) (k := k) h0) =
        zmodFunToFin (fun x ↦ idZMod x h0) := by
      ext x; simp [zmodFunToFin_apply, projZMod_apply, idZMod_apply]
    rwa [heq]),
    fun ⟨hk2, hn1⟩ i₀ ↦ (projZMod_isMultivaluedNC_iff hn hk i₀).mpr ⟨hk2, hn1⟩⟩

/-- At $(k, n) = (2, 1)$, the coordinate projection (and identity) on `Fin 1 → ZMod 2` is
multivalued NC. -/
theorem projZMod_two_one_isMultivaluedNC :
    IsMultivaluedNC Nat.zero_lt_one (zmodFunToFin (projZMod (n := 1) (k := 2) 0)) :=
  (projZMod_isMultivaluedNC_iff (n := 1) (k := 2) Nat.zero_lt_one (by decide) 0).mpr ⟨rfl, rfl⟩

/-- Whenever $3 \le k$ or $2 \le n$, no coordinate projection `projZMod i₀` is multivalued NC. -/
theorem projZMod_not_isMultivaluedNC_of_three_le_or_two_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hbad : 3 ≤ k ∨ 2 ≤ n) (i₀ : Fin n) :
    ¬ IsMultivaluedNC hn (@zmodFunToFin n k ⟨by omega⟩ (projZMod (n := n) (k := k) i₀)) := by
  intro hnc
  have ⟨hk2, hn1⟩ := (projZMod_isMultivaluedNC_iff hn hk i₀).mp hnc
  omega

end ZModExamples

/-! ### Section 2.3: Weak Nested Canalization and `wncCounterexample` -/

section WNC

/-- Every softly nested canalizing function on `Domain Ω` is weakly nested canalizing. -/
theorem snc_implies_wnc {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsSoftlyNestedCanalizing Ω f) :
    IsWeaklyNestedCanalizing Ω f :=
  hf.isWeaklyNestedCanalizing

/-- Every softly nested canalizing multivalued network is weakly nested canalizing. -/
theorem sncNet_implies_wncNet {n : ℕ} {k : Fin n → ℕ}
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    IsWeaklyNestedCanalizingNet F :=
  hF.isWeaklyNestedCanalizingNet

/-- Ternary two-variable witness `[[2, 0, 0], [1, 1, 1], [2, 0, 2]]` separating WNC from SNC and
NC. -/
def wncCounterexample (x : Fin 2 → Fin 3) : Fin 3 :=
  match x 0, x 1 with
  | 0, 0 => 2
  | 0, _ => 0
  | 1, _ => 1
  | 2, 1 => 0
  | 2, _ => 2

/-- Definitional unfolding of `wncCounterexample`. -/
lemma wncCounterexample_def (x : Fin 2 → Fin 3) :
    wncCounterexample x =
      match x 0, x 1 with
      | 0, 0 => 2
      | 0, _ => 0
      | 1, _ => 1
      | 2, 1 => 0
      | 2, _ => 2 :=
  rfl

private lemma liftFun_wncCounterexample_subset {Ω : Fin 2 → Finset ℤ}
    (hΩ : ∀ i, Ω i ⊆ intRange 3) (x : Domain Ω) :
    liftFun wncCounterexample (subsetIncl hΩ x) =
      if (x 0).1 = 0 then (if (x 1).1 = 0 then 2 else 0)
      else if (x 0).1 = 1 then 1
      else if (x 1).1 = 1 then 0 else 2 := by
  rw [liftFun_apply]
  obtain ⟨a_val, ha_eq⟩ : ∃ a_val : Fin 3, a_val = finEquivIntRange.symm (subsetIncl hΩ x 0) :=
    ⟨_, rfl⟩
  obtain ⟨b_val, hb_eq⟩ : ∃ b_val : Fin 3, b_val = finEquivIntRange.symm (subsetIncl hΩ x 1) :=
    ⟨_, rfl⟩
  have ha : (a_val : ℤ) = (x 0).1 := ha_eq ▸ coe_finEquivIntRange_symm (subsetIncl hΩ x 0)
  have hb : (b_val : ℤ) = (x 1).1 := hb_eq ▸ coe_finEquivIntRange_symm (subsetIncl hΩ x 1)
  have hfun : (fun i ↦ finEquivIntRange.symm (subsetIncl hΩ x i)) = ![a_val, b_val] := by
    funext i
    fin_cases i
    · exact ha_eq.symm
    · exact hb_eq.symm
  rw [hfun]
  fin_cases a_val <;> fin_cases b_val <;> simp at ha hb <;> simp [wncCounterexample, ← ha, ← hb]

/-- `wncCounterexample` is WNC. -/
theorem isWeaklyNestedCanalizing_wncCounterexample :
    IsWeaklyNestedCanalizingFun wncCounterexample := by
  rw [isWeaklyNestedCanalizingFun_def]
  let Ω₀ : Fin 2 → Finset ℤ := fun _ ↦ intRange 3
  have hΩ₀ : ∀ i, (Ω₀ i).Nonempty := fun _ ↦ intRange_nonempty (by decide)
  have hgt₀ : 1 < Fintype.card (Domain Ω₀) := by rw [card_domain]; decide
  have hsub0 : ∀ i, Ω₀ i ⊆ intRange 3 := fun _ ↦ Finset.Subset.rfl
  refine .step Ω₀ (liftFun wncCounterexample) hΩ₀ hgt₀ 0 (by decide) 1 (by decide) 1
    (fun x hx ↦ ?_) ?_
  · have h := liftFun_wncCounterexample_subset hsub0 x
    have hx_eq : subsetIncl hsub0 x = x := by ext i; rfl
    rw [hx_eq] at h
    rw [h]
    simp [hx]
  · let Ω₁ := restrictDomain Ω₀ 0 1
    have hΩ₁ : ∀ i, (Ω₁ i).Nonempty := restrictDomain_nonempty hΩ₀ (by decide) 1
    have hΩ₁_0 : Ω₁ 0 = (intRange 3).erase 1 := by
      dsimp only [Ω₁, Ω₀]
      exact restrictDomain_same _ 0 1
    have hΩ₁_1 : Ω₁ 1 = intRange 3 := by
      dsimp only [Ω₁, Ω₀]
      exact restrictDomain_of_ne _ one_ne_zero 1
    have h2_1 : 2 ≤ (Ω₁ 1).card := by rw [hΩ₁_1]; decide
    have hgt₁ : 1 < Fintype.card (Domain Ω₁) := (one_lt_card_domain_iff Ω₁ hΩ₁).mpr ⟨1, h2_1⟩
    have hsub1 : ∀ i, Ω₁ i ⊆ intRange 3 := fun i ↦ restrictDomain_subset Ω₀ 0 1 i
    refine .step Ω₁ (restrictFun Ω₀ 0 1 (liftFun wncCounterexample)) hΩ₁ hgt₁ 1 h2_1 0
      (hΩ₁_1 ▸ by decide) 2 (fun x hx ↦ ?_) ?_
    · have h0 : (x 0).1 = 0 ∨ (x 0).1 = 2 := by
        have hm : (x 0).1 ∈ (intRange 3).erase 1 := hΩ₁_0 ▸ (x 0).2
        have hlt := mem_intRange_iff.mp (Finset.mem_erase.mp hm).2
        have hne1 := (Finset.mem_erase.mp hm).1
        omega
      have h := liftFun_wncCounterexample_subset hsub1 x
      rw [restrictFun_apply]
      change liftFun wncCounterexample (subsetIncl hsub1 x) = 2
      rw [h]
      rcases h0 with h00 | h02
      · simp [h00, hx]
      · simp [h02, hx]
    · let Ω₂ := restrictDomain Ω₁ 1 0
      have hΩ₂ : ∀ i, (Ω₂ i).Nonempty := restrictDomain_nonempty hΩ₁ h2_1 0
      have hΩ₂_0 : Ω₂ 0 = (intRange 3).erase 1 := by
        dsimp only [Ω₂]
        rw [restrictDomain_of_ne _ zero_ne_one, hΩ₁_0]
      have hΩ₂_1 : Ω₂ 1 = (intRange 3).erase 0 := by
        dsimp only [Ω₂]
        rw [restrictDomain_same, hΩ₁_1]
      have h2_2 : 2 ≤ (Ω₂ 1).card := by rw [hΩ₂_1]; decide
      have hgt₂ : 1 < Fintype.card (Domain Ω₂) := (one_lt_card_domain_iff Ω₂ hΩ₂).mpr ⟨1, h2_2⟩
      have hsub2 : ∀ i, Ω₂ i ⊆ intRange 3 := fun i ↦
        Finset.Subset.trans (restrictDomain_subset Ω₁ 1 0 i) (hsub1 i)
      refine .step Ω₂ (restrictFun Ω₁ 1 0 (restrictFun Ω₀ 0 1 (liftFun wncCounterexample)))
        hΩ₂ hgt₂ 1 h2_2 1 (hΩ₂_1 ▸ by decide) 0 (fun x hx ↦ ?_) ?_
      · have h0 : (x 0).1 = 0 ∨ (x 0).1 = 2 := by
          have hm : (x 0).1 ∈ (intRange 3).erase 1 := hΩ₂_0 ▸ (x 0).2
          have hlt := mem_intRange_iff.mp (Finset.mem_erase.mp hm).2
          have hne1 := (Finset.mem_erase.mp hm).1
          omega
        have h := liftFun_wncCounterexample_subset hsub2 x
        rw [restrictFun_apply, restrictFun_apply]
        change liftFun wncCounterexample (subsetIncl hsub2 x) = 0
        rw [h]
        rcases h0 with h00 | h02
        · simp [h00, hx]
        · simp [h02, hx]
      · let Ω₃ := restrictDomain Ω₂ 1 1
        have hΩ₃ : ∀ i, (Ω₃ i).Nonempty := restrictDomain_nonempty hΩ₂ h2_2 1
        have hΩ₃_0 : Ω₃ 0 = (intRange 3).erase 1 := by
          dsimp only [Ω₃]
          rw [restrictDomain_of_ne _ zero_ne_one, hΩ₂_0]
        have hΩ₃_1 : Ω₃ 1 = ((intRange 3).erase 0).erase 1 := by
          dsimp only [Ω₃]
          rw [restrictDomain_same, hΩ₂_1]
        have h2_3 : 2 ≤ (Ω₃ 0).card := by rw [hΩ₃_0]; decide
        have hgt₃ : 1 < Fintype.card (Domain Ω₃) := (one_lt_card_domain_iff Ω₃ hΩ₃).mpr ⟨0, h2_3⟩
        have hsub3 : ∀ i, Ω₃ i ⊆ intRange 3 := fun i ↦
          Finset.Subset.trans (restrictDomain_subset Ω₂ 1 1 i) (hsub2 i)
        refine .step Ω₃
          (restrictFun Ω₂ 1 1 (restrictFun Ω₁ 1 0 (restrictFun Ω₀ 0 1 (liftFun wncCounterexample))))
          hΩ₃ hgt₃ 0 h2_3 0 (hΩ₃_0 ▸ by decide) 0 (fun x hx ↦ ?_) ?_
        · have h2 : (x 1).1 = 2 := by
            have hm : (x 1).1 ∈ ((intRange 3).erase 0).erase 1 := hΩ₃_1 ▸ (x 1).2
            have hne1 := (Finset.mem_erase.mp hm).1
            have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            have hlt := mem_intRange_iff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
            omega
          have h := liftFun_wncCounterexample_subset hsub3 x
          rw [restrictFun_apply, restrictFun_apply, restrictFun_apply]
          change liftFun wncCounterexample (subsetIncl hsub3 x) = 0
          rw [h]
          simp [hx, h2]
        · refine .base (restrictDomain Ω₃ 0 0) _ (restrictDomain_nonempty hΩ₃ h2_3 0) ?_
          rw [card_domain, Fin.prod_univ_two, restrictDomain_same,
            restrictDomain_of_ne _ one_ne_zero, hΩ₃_0, hΩ₃_1]
          decide

private def mkIntPoint {k : ℕ} (a b : Fin k) : Domain (fun _ : Fin 2 ↦ intRange k) :=
  fun i ↦ if i = 0 then finEquivIntRange a else finEquivIntRange b

private lemma eval_wnc_mkIntPoint (a b : Fin 3) :
    liftFun wncCounterexample (mkIntPoint a b) = wncCounterexample ![a, b] := by
  simp only [liftFun_apply, mkIntPoint]
  congr 1
  ext i
  fin_cases i <;> simp

/-- `wncCounterexample` is not SNC. -/
theorem not_isSoftlyNestedCanalizing_wncCounterexample :
    ¬ IsSoftlyNestedCanalizingFun wncCounterexample := by
  rw [isSoftlyNestedCanalizingFun_def]
  intro hsnc
  cases hsnc with
  | base _ _ _ hcard =>
      rw [card_domain] at hcard
      simp at hcard
  | step Ω f hne _ i _ a _ hext b hcan _ =>
      have ha : a = 0 ∨ a = 2 := by
        rcases hext with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
      fin_cases i <;> rcases ha with rfl | rfl
      · have h00 := hcan (mkIntPoint 0 0) (by simp [mkIntPoint])
        have h01 := hcan (mkIntPoint 0 1) (by simp [mkIntPoint])
        rw [eval_wnc_mkIntPoint] at h00 h01
        have hne0 : (2 : Fin 3) ≠ 0 := by decide
        exact hne0 (h00.trans h01.symm)
      · have h20 := hcan (mkIntPoint 2 0) (by simp [mkIntPoint])
        have h21 := hcan (mkIntPoint 2 1) (by simp [mkIntPoint])
        rw [eval_wnc_mkIntPoint] at h20 h21
        have hne0 : (2 : Fin 3) ≠ 0 := by decide
        exact hne0 (h20.trans h21.symm)
      · have h00 := hcan (mkIntPoint 0 0) (by simp [mkIntPoint])
        have h10 := hcan (mkIntPoint 1 0) (by simp [mkIntPoint])
        rw [eval_wnc_mkIntPoint] at h00 h10
        have hne0 : (2 : Fin 3) ≠ 1 := by decide
        exact hne0 (h00.trans h10.symm)
      · have h02 := hcan (mkIntPoint 0 2) (by simp [mkIntPoint])
        have h12 := hcan (mkIntPoint 1 2) (by simp [mkIntPoint])
        rw [eval_wnc_mkIntPoint] at h02 h12
        have hne0 : (0 : Fin 3) ≠ 1 := by decide
        exact hne0 (h02.trans h12.symm)

/-- `wncCounterexample` is not multivalued NC. -/
theorem not_isMultivaluedNC_wncCounterexample :
    ¬ IsMultivaluedNC Nat.zero_lt_two wncCounterexample :=
  fun h ↦ not_isSoftlyNestedCanalizing_wncCounterexample
    (isSoftlyNestedCanalizing_of_isMultivaluedNC h)

/-- Ternary two-variable witness `[[2, 0, 0], [1, 1, 1], [2, 0, 2]]` on `Fin 2 → ZMod 3`. -/
def wncZModCounterexample (x : Fin 2 → ZMod 3) : ZMod 3 :=
  match (ZMod.finEquiv 3).symm (x 0), (ZMod.finEquiv 3).symm (x 1) with
  | 0, 0 => 2
  | 0, _ => 0
  | 1, _ => 1
  | 2, 1 => 0
  | 2, _ => 2

/-- Definitional unfolding of `wncZModCounterexample`. -/
lemma wncZModCounterexample_def (x : Fin 2 → ZMod 3) :
    wncZModCounterexample x =
      match (ZMod.finEquiv 3).symm (x 0), (ZMod.finEquiv 3).symm (x 1) with
      | 0, 0 => 2
      | 0, _ => 0
      | 1, _ => 1
      | 2, 1 => 0
      | 2, _ => 2 :=
  rfl

@[simp, grind =]
lemma wncZModCounterexample_apply (x : Fin 2 → ZMod 3) :
    wncZModCounterexample x =
      match (ZMod.finEquiv 3).symm (x 0), (ZMod.finEquiv 3).symm (x 1) with
      | 0, 0 => 2
      | 0, _ => 0
      | 1, _ => 1
      | 2, 1 => 0
      | 2, _ => 2 :=
  rfl

/-- Transporting `wncZModCounterexample` along `ZMod.finEquiv 3` recovers `wncCounterexample`. -/
lemma zmodFunToFin_wncZModCounterexample :
    zmodFunToFin wncZModCounterexample = wncCounterexample := by
  ext x
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, a = x 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b = x 1 := ⟨_, rfl⟩
  have hx : x = ![a, b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  rw [hx, zmodFunToFin_apply]
  fin_cases a <;> fin_cases b <;>
    · rw [wncZModCounterexample_apply, wncCounterexample_def]; decide

/-- `wncZModCounterexample` lifts to a WNC function on `intRange 3`. -/
theorem wncZModCounterexample_wnc :
    IsWeaklyNestedCanalizing (fun _ ↦ intRange 3) (liftZModFun wncZModCounterexample) := by
  have hwnc := ((isWeaklyNestedCanalizingFun_def _).mp
    isWeaklyNestedCanalizing_wncCounterexample).comp (ZMod.finEquiv 3)
  refine hwnc.of_fun_eq fun x ↦ ?_
  have h := congrFun zmodFunToFin_wncZModCounterexample (fun i ↦ finEquivIntRange.symm (x i))
  simpa [Function.comp_apply, liftFun_apply, liftZModFun_apply, zmodFunToFin_apply] using
    (congrArg (ZMod.finEquiv 3) h).symm

/-- `wncZModCounterexample` is not softly nested canalizing. -/
theorem wncZModCounterexample_not_snc :
    ¬ IsSoftlyNestedCanalizing (fun _ ↦ intRange 3) (liftZModFun wncZModCounterexample) := by
  intro hsnc
  have hfin : IsSoftlyNestedCanalizingFun wncCounterexample := by
    rw [isSoftlyNestedCanalizingFun_def]
    refine (hsnc.comp (ZMod.finEquiv 3).symm).of_fun_eq fun x ↦ ?_
    have h := congrFun zmodFunToFin_wncZModCounterexample (fun i ↦ finEquivIntRange.symm (x i))
    simpa [Function.comp_apply, liftFun_apply, liftZModFun_apply, zmodFunToFin_apply] using h
  exact not_isSoftlyNestedCanalizing_wncCounterexample hfin

/-- `wncZModCounterexample` is not multivalued NC. -/
theorem wncZModCounterexample_not_nc :
    ¬ IsMultivaluedNC Nat.zero_lt_two (zmodFunToFin wncZModCounterexample) := by
  rw [zmodFunToFin_wncZModCounterexample]
  exact not_isMultivaluedNC_wncCounterexample

end WNC

end Papers.arxiv_2305_13766

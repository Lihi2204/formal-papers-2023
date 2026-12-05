module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.UltimateCompleteness

/-!
# General Framework Counterexamples (Section 4 and Subsection 5.2 Remark)

This module proves compiling counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the Section 4 Theorem, Eq. `(4.4)`, and Subsection 5.2 Remark
of Shoichi Kamada, *On the construction of a family of sets of positive integers closed under taking
subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.nonMono_greedyF_counterexample`: non-monotone operator satisfying
  `J ∅ = ∅` and `CoInfiniteOnFinset J`, with `forbFamily J` perfect and a lower set, whose
  `greedyF J` leaves `forbFamily J` and whose range fails Condition `(I)` (`IsLowerSet`).
- `Papers.arxiv_2306_10895.greedyF_not_surjective_univ_witness`: monotone, co-infinite operator
  with `J ∅ = ∅` for which `greedyF J` fails to surject onto the perfect lower-set family
  `Set.univ`.
- `Papers.arxiv_2306_10895.not_isLowerSet_disjoint_plusOp_counterexample`: non-monotone operator
  satisfying `J ∅ = ∅` and `CoInfiniteOnFinset J` for which even the v2 Eq. `(4.4)` family
  `{A : Set ℕ+ | A ∩ plusOp J A = ∅}` fails Condition `(I)` (`IsLowerSet`).

## Source correspondence

- `Construction2025.tex`:
  - Section 4, Eq. `(4.2)`–`(4.4)` (`\label{eq:cJ+}`, lines 528–563), Theorem (lines 652–663), and
    Subsection 5.2 Remark (lines 802–805):
    `Papers.arxiv_2306_10895.nonMono_greedyF_counterexample`,
    `Papers.arxiv_2306_10895.greedyF_not_surjective_univ_witness`,
    `Papers.arxiv_2306_10895.not_isLowerSet_disjoint_plusOp_counterexample`.

## Formalization notes

See `Papers/arxiv_2306_10895/README.md` for notes on the necessity of monotonicity of `𝒥` and
the restriction to the forbidden-structure family `𝒜_𝒥` in Section 4 (`Construction2025.tex`,
lines 528–666) and the Subsection 5.2 Remark (`Construction2025.tex`, lines 802–805). Without
monotonicity of `𝒥`, both `Set.range (greedyF J)` (`nonMono_greedyF_counterexample`) and the
Eq. `(4.4)` family `{A | A ∩ 𝒥^+(A) = ∅}` (`not_isLowerSet_disjoint_plusOp_counterexample`) can
fail Condition `(I)`.
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set

open scoped Papers.arxiv_2306_10895

private lemma pnat_one_le (x : ℕ+) : (1 : ℕ+) ≤ x :=
  Nat.succ_le_of_lt x.2

private lemma greedyNext_eq_of_mem_cover {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    {A B : Finset ℕ+} {c : ℕ+}
    (hcov : ∀ x < c, x ∈ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+))
    (hc : c ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+)) :
    greedyNext J A B = c :=
  le_antisymm ((isLeast_greedyNext hcoinf A B).2 hc)
    (not_lt.mp fun hlt ↦ greedyNext_notMem hcoinf A B (hcov _ hlt))

private lemma greedyElem_one_eq_one {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) :
    greedyElem J σ 1 = 1 := by
  rw [greedyElem_def, show (1 : ℕ+).natPred = 0 from rfl, greedyA_zero, greedyB_zero]
  refine greedyNext_eq_of_mem_cover hcoinf (fun x hx ↦ (not_lt_of_ge (pnat_one_le x) hx).elim) ?_
  simp [h0]

/-- Counterexample when `Monotone J` is omitted: `J A := if A = {1} then {2} else ∅` satisfies
`J ∅ = ∅` and `CoInfiniteOnFinset J`, and `forbFamily J` is both `Perfect` and `IsLowerSet`,
yet `greedyF J` maps outside `forbFamily J` and `Set.range (greedyF J)` fails Condition `(I)`. -/
theorem nonMono_greedyF_counterexample :
    let J : Set ℕ+ → Set ℕ+ := fun A ↦ by classical exact if A = ({1} : Set ℕ+) then {2} else ∅
    J ∅ = ∅ ∧ CoInfiniteOnFinset J ∧
      Perfect (forbFamily J) ∧ IsLowerSet (forbFamily J) ∧
      (∃ σ : ℕ+ → Fin 2, greedyF J σ ∉ forbFamily J) ∧
      ¬ IsLowerSet (Set.range (greedyF J)) := by
  classical
  let J : Set ℕ+ → Set ℕ+ := fun A ↦ if A = ({1} : Set ℕ+) then {2} else ∅
  have hco : CoInfiniteOnFinset J := fun S ↦ by
    refine ((Set.finite_singleton (2 : ℕ+)).subset fun x hx ↦ ?_).infinite_compl
    dsimp [J] at hx
    split_ifs at hx <;> simp_all
  have hJ0 : J ∅ = ∅ := ite_eq_right_iff.mpr fun h ↦
    absurd (h.symm ▸ Set.mem_singleton (1 : ℕ+)) (Set.notMem_empty 1)
  have hJ1 : J ({1} : Set ℕ+) = {2} := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hJ13 : J ({1, 3} : Set ℕ+) = ∅ := ite_eq_right_iff.mpr fun h ↦ by
    have : (3 : ℕ+) ∈ ({1} : Set ℕ+) := h ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 3)
    simp at this
  have hforb_eq : forbFamily J = {A : Set ℕ+ | ¬ ((1 : ℕ+) ∈ A ∧ (2 : ℕ+) ∈ A)} := by
    ext A
    simp only [mem_forbFamily_iff, Set.mem_ofPred_eq]
    constructor
    · rintro hA ⟨h1, h2⟩
      have hIio : A ∩ Set.Iio 2 = ({1} : Set ℕ+) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, hx2⟩ ↦ ?_, by rintro rfl; exact ⟨h1, by decide⟩⟩
        change (x : ℕ) < 2 at hx2
        have hxp : 1 ≤ (x : ℕ) := x.2
        exact PNat.coe_injective (show (x : ℕ) = 1 by omega)
      exact hA 2 h2 (by rw [hIio, hJ1]; rfl)
    · intro hnot12 x hxA hxJ
      dsimp [J] at hxJ
      split_ifs at hxJ with hIio
      · have hx2 : x = 2 := Set.mem_singleton_iff.mp hxJ
        subst hx2
        have h1 : (1 : ℕ+) ∈ A := by
          have hm : (1 : ℕ+) ∈ A ∩ Set.Iio 2 := hIio ▸ Set.mem_singleton 1
          exact hm.1
        exact hnot12 ⟨h1, hxA⟩
      · exact hxJ.elim
  have hlower : IsLowerSet (forbFamily J) := by
    rw [hforb_eq, isLowerSet_setPNat_iff]
    intro A hA B hBA ⟨h1B, h2B⟩
    exact hA ⟨hBA h1B, hBA h2B⟩
  have hperf : Perfect (forbFamily J) := by
    rw [perfect_iff_no_isolated]
    refine ⟨isClosed_forbFamily J, fun A hA N ↦ ?_⟩
    let x : ℕ+ := max N 2 + 1
    have hNx : N < x := lt_of_le_of_lt (le_max_left N 2) (PNat.lt_add_right _ 1)
    have h2x : (2 : ℕ+) < x := lt_of_le_of_lt (le_max_right N 2) (PNat.lt_add_right _ 1)
    have hx1 : x ≠ 1 := ne_of_gt (lt_trans (by decide : (1 : ℕ+) < 2) h2x)
    have hx2 : x ≠ 2 := ne_of_gt h2x
    let B : Set ℕ+ := if x ∈ A then A \ {x} else insert x A
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [hforb_eq] at hA ⊢
      simp only [Set.mem_ofPred_eq] at hA ⊢
      rintro ⟨h1B, h2B⟩
      by_cases hxA : x ∈ A
      · simp only [B, ite_eq_left hxA, Set.mem_sdiff, Set.mem_singleton_iff] at h1B h2B
        exact hA ⟨h1B.1, h2B.1⟩
      · simp only [B, ite_eq_right hxA, Set.mem_insert_iff] at h1B h2B
        exact hA ⟨h1B.resolve_left hx1.symm, h2B.resolve_left hx2.symm⟩
    · intro heq
      have hx := Set.ext_iff.mp heq x
      by_cases hxA : x ∈ A <;> simp [B, hxA] at hx
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic]
      refine and_congr_left fun hy ↦ ?_
      have hne : y ≠ x := ne_of_lt (lt_of_le_of_lt hy hNx)
      by_cases hxA : x ∈ A <;> simp [B, hxA, hne]
  have hstep1 : ∀ τ : ℕ+ → Fin 2, greedyElem J τ 1 = 1 :=
    fun τ ↦ greedyElem_one_eq_one hJ0 hco τ
  have hA1 : ∀ τ : ℕ+ → Fin 2, τ 1 = 1 → greedyA J τ 1 = {1} ∧ greedyB J τ 1 = ∅ := by
    intro τ h1
    rw [greedyA_succ, greedyB_succ, show (0 : ℕ).succPNat = 1 from rfl, greedyA_zero,
      greedyB_zero, hstep1, ite_eq_left h1, ite_eq_left h1]
    simp
  have hstep2 : ∀ τ : ℕ+ → Fin 2, τ 1 = 1 → greedyElem J τ 2 = 3 := fun τ h1 ↦ by
    obtain ⟨hA, hB⟩ := hA1 τ h1
    rw [greedyElem_def, show (2 : ℕ+).natPred = 1 from rfl, hA, hB]
    refine greedyNext_eq_of_mem_cover hco (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 3 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with h | h
      · exact Or.inl (Or.inl (by
          rw [(PNat.coe_injective h : x = 1)]; exact Finset.mem_singleton_self 1))
      · exact Or.inl (Or.inr (by
          rw [(PNat.coe_injective h : x = 2), Finset.coe_singleton, hJ1]; rfl))
    · rw [Finset.coe_singleton, hJ1]; simp
  let σ : ℕ+ → Fin 2 := charEquiv ({1, 2, 3} : Set ℕ+)
  have hσ1 : σ 1 = 1 := (charEquiv_eq_one_iff _ _).mpr (Or.inl rfl)
  have hσ2 : σ 2 = 1 := (charEquiv_eq_one_iff _ _).mpr (Or.inr (Or.inl rfl))
  have hσ3 : σ 3 = 1 := (charEquiv_eq_one_iff _ _).mpr (Or.inr (Or.inr rfl))
  have hA2 : greedyA J σ 2 = {1, 3} ∧ greedyB J σ 2 = ∅ := by
    obtain ⟨hA, hB⟩ := hA1 σ hσ1
    rw [greedyA_succ, greedyB_succ, show (1 : ℕ).succPNat = 2 from rfl, hstep2 σ hσ1,
      ite_eq_left hσ2, ite_eq_left hσ2, hA, hB]
    refine ⟨?_, rfl⟩
    ext x; simp [or_comm]
  have hstep3 : greedyElem J σ 3 = 2 := by
    rw [greedyElem_def, show (3 : ℕ+).natPred = 2 from rfl, hA2.1, hA2.2]
    refine greedyNext_eq_of_mem_cover hco (fun x hx ↦ ?_) ?_
    · have hx1 : x = 1 := PNat.coe_injective (show (x : ℕ) = 1 by
        change (x : ℕ) < 2 at hx; have hxp : 1 ≤ (x : ℕ) := x.2; omega)
      subst hx1; exact Or.inl (Or.inl (by simp))
    · simp [Finset.coe_insert, Finset.coe_singleton, hJ13]
  have hA3 : greedyA J σ 3 = {1, 2, 3} := by
    rw [greedyA_succ, show (2 : ℕ).succPNat = 3 from rfl, hstep3, ite_eq_left hσ3, hA2.1]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hFσ : greedyF J σ = {1, 2, 3} := by
    ext x; rw [mem_greedyF_iff]; constructor
    · rintro ⟨n, rfl, hn1⟩
      have hn3 : n ≤ 3 := by
        by_contra! hgt
        have : n ∈ ({1, 2, 3} : Set ℕ+) := (charEquiv_eq_one_iff _ _).mp hn1
        rcases this with rfl | rfl | rfl <;> exact not_lt_of_ge (by decide) hgt
      have hmem : greedyElem J σ n ∈ greedyA J σ 3 := (mem_greedyA_iff σ).mpr ⟨n, hn3, rfl, hn1⟩
      simpa [hA3] using hmem
    · intro hx
      have hmem : x ∈ greedyA J σ 3 := by simpa [hA3] using hx
      obtain ⟨k, _, hkx, hk1⟩ := (mem_greedyA_iff σ).mp hmem
      exact ⟨k, hkx, hk1⟩
  refine ⟨hJ0, hco, hperf, hlower, ⟨σ, fun hforb ↦ ?_⟩, fun hher ↦ ?_⟩
  · have h2 : (2 : ℕ+) ∈ greedyF J σ := by rw [hFσ]; simp
    have hIio : greedyF J σ ∩ Set.Iio 2 = {1} := by
      rw [hFσ]; ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Iio]
      refine ⟨fun ⟨hx, hx2⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inl rfl, by decide⟩⟩
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact absurd hx2 (by decide)
      · exact absurd hx2 (by decide)
    exact hforb 2 h2 (by change (2 : ℕ+) ∈ J (greedyF J σ ∩ Set.Iio 2); rw [hIio, hJ1]; rfl)
  · have h12 : ({1, 2} : Set ℕ+) ∈ Set.range (greedyF J) :=
      hher (by rw [hFσ]; rintro x (rfl | rfl) <;> simp) ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := h12
    have hτ1 : τ 1 = 1 := by
      by_contra h0
      have hA1' : greedyA J τ 1 = ∅ ∧ greedyB J τ 1 = {1} := by
        rw [greedyA_succ, greedyB_succ, show (0 : ℕ).succPNat = 1 from rfl, greedyA_zero,
          greedyB_zero, hstep1, ite_eq_right h0, ite_eq_right h0]
        simp
      have h1_not : ∀ m : ℕ, 1 ≤ m → (1 : ℕ+) ∉ greedyA J τ m ∧ (1 : ℕ+) ∈ greedyB J τ m := by
        intro m hm; induction m with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_or_lt_of_le hm with h1 | hgt
          · rw [← h1, hA1'.1, hA1'.2]; simp
          · obtain ⟨ihA, ihB⟩ := ih (Nat.lt_succ_iff.mp hgt)
            have hne1 : greedyElem J τ m.succPNat ≠ 1 := fun heq ↦
              greedyElem_notMem_greedyB hco τ m.succPNat
                (by rw [Nat.natPred_succPNat, heq]; exact ihB)
            rw [greedyA_succ, greedyB_succ]
            split_ifs
            · exact ⟨fun h ↦ (Finset.mem_insert.mp h).elim hne1.symm ihA, ihB⟩
            · exact ⟨ihA, Finset.mem_insert_of_mem ihB⟩
      have h1F : (1 : ℕ+) ∈ greedyF J τ := hτ.symm ▸ Set.mem_insert 1 _
      obtain ⟨k, hkx, hk1⟩ := (mem_greedyF_iff τ).mp h1F
      exact (h1_not k k.2).1 ((mem_greedyA_iff τ).mpr ⟨k, le_rfl, hkx, hk1⟩)
    have hτ2 : τ 2 ≠ 1 := fun h2 ↦ by
      have h3F : (3 : ℕ+) ∈ greedyF J τ := (mem_greedyF_iff τ).mpr ⟨2, hstep2 τ hτ1, h2⟩
      rw [hτ] at h3F; simp at h3F
    have hA_fix : ∀ m : ℕ, 2 ≤ m → greedyA J τ m = {1} ∧ (3 : ℕ+) ∈ greedyB J τ m := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hm with h2 | hgt
        · rw [← h2]
          obtain ⟨hA, hB⟩ := hA1 τ hτ1
          rw [greedyA_succ, greedyB_succ, show (1 : ℕ).succPNat = 2 from rfl, hstep2 τ hτ1,
            ite_eq_right hτ2, ite_eq_right hτ2, hA, hB]
          simp
        · obtain ⟨ihA, ihB⟩ := ih (Nat.lt_succ_iff.mp hgt)
          have hne2 : greedyElem J τ m.succPNat ≠ 2 := fun heq ↦
            greedyElem_notMem_J hco τ m.succPNat
              (by rw [Nat.natPred_succPNat, ihA, Finset.coe_singleton, heq, hJ1]; rfl)
          have hne1 : greedyElem J τ m.succPNat ≠ 1 := fun heq ↦
            greedyElem_notMem_greedyA hco τ m.succPNat
              (by rw [Nat.natPred_succPNat, ihA, heq]; exact Finset.mem_singleton_self 1)
          have hτm : τ m.succPNat ≠ 1 := fun hm1 ↦ by
            have he_mem : greedyElem J τ m.succPNat ∈ ({1, 2} : Set ℕ+) :=
              hτ ▸ (mem_greedyF_iff τ).mpr ⟨m.succPNat, rfl, hm1⟩
            rcases he_mem with h | h <;> [exact hne1 h; exact hne2 h]
          rw [greedyA_succ, greedyB_succ, ite_eq_right hτm, ite_eq_right hτm, ihA]
          exact ⟨rfl, Finset.mem_insert_of_mem ihB⟩
    have h2F : (2 : ℕ+) ∈ greedyF J τ := hτ.symm ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 2)
    rw [greedyF_def, Set.mem_iUnion] at h2F
    obtain ⟨m, hm⟩ := h2F
    have hm' : (2 : ℕ+) ∈ greedyA J τ (max m 2) := greedyA_mono J τ (le_max_left m 2) hm
    rw [(hA_fix (max m 2) (le_max_right m 2)).1, Finset.mem_singleton] at hm'
    simp at hm'

/-- Even when `J ∅ = ∅`, `Monotone J`, and `CoInfiniteOnFinset J` hold and `𝒜 = Set.univ` is
perfect and hereditary (`IsLowerSet`), `greedyF J` need not surject onto `𝒜` if
`𝒜 ≠ forbFamily J`. -/
theorem greedyF_not_surjective_univ_witness :
    let J : Set ℕ+ → Set ℕ+ := fun A ↦ by classical exact if A.Nonempty then {2} else ∅
    J ∅ = ∅ ∧ Monotone J ∧ CoInfiniteOnFinset J ∧
      Perfect (Set.univ : Set (Set ℕ+)) ∧ IsLowerSet (Set.univ : Set (Set ℕ+)) ∧
      ({1, 2} : Set ℕ+) ∉ Set.range (greedyF J) := by
  classical
  let J : Set ℕ+ → Set ℕ+ := fun A ↦ by classical exact if A.Nonempty then {2} else ∅
  have hJ_eq : ∀ A : Set ℕ+, J A = if A.Nonempty then {2} else ∅ := fun A ↦ by
    dsimp [J]
  have h0 : J ∅ = ∅ := by
    rw [hJ_eq, ite_eq_right_iff]
    intro h
    exact absurd h Set.not_nonempty_empty
  have hmono : Monotone J := fun A B hAB x hx ↦ by
    rw [hJ_eq] at hx ⊢
    split_ifs at hx with hA
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hA.mono hAB) h]; exact hx
    · exact hx.elim
  have hco : CoInfiniteOnFinset J := fun S ↦ by
    refine ((Set.finite_singleton (2 : ℕ+)).subset fun x hx ↦ ?_).infinite_compl
    rw [hJ_eq] at hx; split_ifs at hx <;> simp_all
  refine ⟨h0, hmono, hco, perfect_univ_setPNat, isLowerSet_univ, ?_⟩
  rintro ⟨τ, hτ⟩
  have h1_eq : greedyElem J τ 1 = 1 := greedyElem_one_eq_one h0 hco τ
  have hτ1 : τ 1 = 1 := by
    by_contra hnot
    have h1mem : (1 : ℕ+) ∈ greedyF J τ := hτ.symm ▸ Set.mem_insert 1 _
    obtain ⟨k, hk, hk1⟩ := (mem_greedyF_iff τ).mp h1mem
    have hkle : k ≤ 1 := hk ▸ le_greedyElem hmono hco τ k
    exact hnot ((le_antisymm hkle (pnat_one_le k)) ▸ hk1)
  have hA1 : greedyA J τ 1 = {1} := by
    rw [greedyA_succ, show (0 : ℕ).succPNat = 1 from rfl, greedyA_zero, h1_eq, ite_eq_left hτ1]
    simp
  have h2_not : (2 : ℕ+) ∉ greedyF J τ := by
    rw [mem_greedyF_iff]
    rintro ⟨k, hkx, _⟩
    have h2lt : (1 : ℕ+) < k := lt_of_le_of_ne (pnat_one_le k) fun heq ↦ by
      rw [← heq, h1_eq] at hkx; simp at hkx
    have h2le : 2 ≤ k := PNat.add_one_le_iff.mpr h2lt
    have hne1 : greedyElem J τ 2 ≠ 1 := by
      have hlt12 : (1 : ℕ+) < 2 := by decide
      have h1lt := strictMono_greedyElem hmono hco τ hlt12
      rw [h1_eq] at h1lt
      exact (ne_of_lt h1lt).symm
    have hne2 : greedyElem J τ 2 ≠ 2 := fun heq ↦
      greedyElem_notMem_J hco τ 2 (by
        rw [show (2 : ℕ+).natPred = 1 from rfl, hA1, Finset.coe_singleton, heq, hJ_eq]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.singleton_nonempty 1) h]; rfl)
    have h3 : (3 : ℕ+) ≤ greedyElem J τ 2 := by
      change 3 ≤ (greedyElem J τ 2 : ℕ)
      have h1' : (greedyElem J τ 2 : ℕ) ≠ 1 := fun h ↦ hne1 (PNat.coe_injective h)
      have h2' : (greedyElem J τ 2 : ℕ) ≠ 2 := fun h ↦ hne2 (PNat.coe_injective h)
      have hpos : 1 ≤ (greedyElem J τ 2 : ℕ) := (greedyElem J τ 2).2
      omega
    have hlt : (2 : ℕ+) < greedyElem J τ k := lt_of_lt_of_le (by decide : (2 : ℕ+) < 3)
      (h3.trans ((strictMono_greedyElem hmono hco τ).monotone h2le))
    exact (ne_of_gt hlt) hkx
  exact h2_not (hτ.symm ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 2))

/-- Counterexample showing that without monotonicity of `J`, even the Eq. `(4.4)` family
`{A : Set ℕ+ | A ∩ plusOp J A = ∅}` need not satisfy Condition `(I)` (`IsLowerSet`):
for `J A := if A = {1, 3} then {4} else ∅`, `A = {1, 2, 3, 4}` satisfies `A ∩ plusOp J A = ∅`
(indeed `plusOp J A = ∅`), whereas its subset `B = {1, 3, 4}` satisfies
`4 ∈ B ∩ plusOp J B`. -/
theorem not_isLowerSet_disjoint_plusOp_counterexample :
    let J : Set ℕ+ → Set ℕ+ := fun A ↦ by
      classical exact if A = ({1, 3} : Set ℕ+) then {4} else ∅
    J ∅ = ∅ ∧ CoInfiniteOnFinset J ∧
      ¬ IsLowerSet {A : Set ℕ+ | A ∩ plusOp J A = ∅} := by
  classical
  let J : Set ℕ+ → Set ℕ+ := fun A ↦ by
    classical exact if A = ({1, 3} : Set ℕ+) then {4} else ∅
  have hJ_eq : ∀ A : Set ℕ+, J A = if A = ({1, 3} : Set ℕ+) then {4} else ∅ := fun A ↦ by
    dsimp [J]
  have hJ0 : J ∅ = ∅ := by
    rw [hJ_eq, ite_eq_right_iff]
    intro h
    exact absurd (h.symm ▸ Set.mem_insert (1 : ℕ+) _) (Set.notMem_empty 1)
  have hco : CoInfiniteOnFinset J := fun S ↦ by
    refine ((Set.finite_singleton (4 : ℕ+)).subset fun x hx ↦ ?_).infinite_compl
    rw [hJ_eq] at hx
    split_ifs at hx <;> simp_all
  refine ⟨hJ0, hco, fun hlower ↦ ?_⟩
  let A : Set ℕ+ := {1, 2, 3, 4}
  let B : Set ℕ+ := {1, 3, 4}
  have hA_plus : plusOp J A = ∅ := by
    ext x
    simp only [mem_plusOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro m hmA _ hxJ
    rw [hJ_eq] at hxJ
    split_ifs at hxJ with heq
    · have hm' : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
        simpa [A] using hmA
      rcases hm' with rfl | rfl | rfl | rfl
      · have h3 : (3 : ℕ+) ∈ A ∩ Set.Iic (1 : ℕ+) :=
          heq ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 3)
        exact absurd h3.2 (by decide)
      · have h2 : (2 : ℕ+) ∈ ({1, 3} : Set ℕ+) := heq ▸ ⟨by simp [A], by decide⟩
        simp at h2
      · have h2 : (2 : ℕ+) ∈ ({1, 3} : Set ℕ+) := heq ▸ ⟨by simp [A], by decide⟩
        simp at h2
      · have h2 : (2 : ℕ+) ∈ ({1, 3} : Set ℕ+) := heq ▸ ⟨by simp [A], by decide⟩
        simp at h2
    · exact hxJ
  have hA_mem : A ∈ {S : Set ℕ+ | S ∩ plusOp J S = ∅} := by
    change A ∩ plusOp J A = ∅
    rw [hA_plus, Set.inter_empty]
  have hBA : B ⊆ A := by
    intro x hx
    have hx' : x = 1 ∨ x = 3 ∨ x = 4 := by simpa [B] using hx
    rcases hx' with rfl | rfl | rfl <;> simp [A]
  have hB_mem : B ∈ {S : Set ℕ+ | S ∩ plusOp J S = ∅} := hlower hBA hA_mem
  change B ∩ plusOp J B = ∅ at hB_mem
  have hBIic : B ∩ Set.Iic (3 : ℕ+) = ({1, 3} : Set ℕ+) := by
    ext x
    simp only [B, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx (by decide)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by decide⟩
      · exact ⟨Or.inr (Or.inl rfl), by decide⟩
  have h4plus : (4 : ℕ+) ∈ plusOp J B := by
    refine mem_plusOp_iff.mpr ⟨3, by simp [B], by decide, ?_⟩
    rw [hBIic, hJ_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rfl
  have h4inter : (4 : ℕ+) ∈ B ∩ plusOp J B := ⟨by simp [B], h4plus⟩
  rw [hB_mem] at h4inter
  exact h4inter

end Papers.arxiv_2306_10895

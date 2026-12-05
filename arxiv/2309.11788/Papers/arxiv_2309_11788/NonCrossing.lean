module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.LatticePath.ExcursionArea
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2309_11788.Defs

/-!
# Non-Crossing Arc Diagrams and Motzkin Path Bijection

This module formalizes non-crossing matchings (arc diagrams) on `Fin n`, their basic inversion
properties for `Combinatorics.decPerm n`, their explicit step-preserving bijection with
`Combinatorics.MotzkinPath n 0 0`, and their Motzkin-number enumeration. The characterization of
valid `1`-subgraphs of `Combinatorics.decPerm n` as non-crossing matchings and the concrete
examples/counterexamples are formalized in `Papers.arxiv_2309_11788.NonCrossingBijection`.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 3.2 (`\label{subsec:Motz_non_crossing_diagrams}`, non-crossing matchings `NC_n` and
  their step-preserving bijection with Motzkin paths).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Inversions of `Combinatorics.decPerm` and non-crossing matchings -/

/-- Every strictly increasing pair `(j, i)` is an inversion of `Combinatorics.decPerm n`. -/
theorem mem_invSet_decPerm {n : ℕ} {e : Fin n × Fin n} :
    e ∈ invSet (Combinatorics.decPerm n) ↔ e.1 < e.2 := by
  rw [mem_invSet]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [Fin.lt_def, Combinatorics.decPerm_apply, Combinatorics.decPerm_apply]
  have hlt : e.1.1 < e.2.1 := h
  have h2 : e.2.1 < n := e.2.2
  omega

/-- `Combinatorics.decPerm n` is strictly order-reversing. -/
theorem decPerm_lt_iff {n : ℕ} {i j : Fin n} :
    Combinatorics.decPerm n i < Combinatorics.decPerm n j ↔ j < i := by
  simp only [Fin.lt_def, Combinatorics.decPerm_apply]
  have hi := i.2
  have hj := j.2
  omega

/-- `Combinatorics.decPerm n` is order-reversing. -/
theorem decPerm_le_iff {n : ℕ} {i j : Fin n} :
    Combinatorics.decPerm n i ≤ Combinatorics.decPerm n j ↔ j ≤ i := by
  simp only [Fin.le_def, Combinatorics.decPerm_apply]
  have hi := i.2
  have hj := j.2
  omega

/-- `Combinatorics.decPerm n` is an involution. -/
theorem decPerm_decPerm {n : ℕ} (i : Fin n) :
    Combinatorics.decPerm n (Combinatorics.decPerm n i) = i := by
  have h := (Combinatorics.decPerm n).apply_symm_apply i
  rwa [Combinatorics.decPerm_symm] at h

/-- A finset `Δ` of directed arcs `(j, i)` on `Fin n` is a non-crossing matching if every arc
satisfies `j < i`, distinct arcs share no endpoints (matching condition), and no two arcs
`(i, k)` and `(j, l)` satisfy `i < j < k < l` (non-crossing condition). -/
def IsNonCrossingMatching {n : ℕ} (Δ : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ Δ, e.1 < e.2) ∧
  (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
  (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2))

/-- Definitional unfolding of `IsNonCrossingMatching`. -/
theorem isNonCrossingMatching_def {n : ℕ} (Δ : Finset (Fin n × Fin n)) :
    IsNonCrossingMatching Δ =
      ((∀ e ∈ Δ, e.1 < e.2) ∧
      (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2))) := by
  rfl

/-- Characterization of `IsNonCrossingMatching`. -/
@[simp]
theorem isNonCrossingMatching_iff {n : ℕ} {Δ : Finset (Fin n × Fin n)} :
    IsNonCrossingMatching Δ ↔
      (∀ e ∈ Δ, e.1 < e.2) ∧
      (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) := by
  rfl

instance instDecidablePredIsNonCrossingMatching {n : ℕ} :
    DecidablePred (@IsNonCrossingMatching n) := fun Δ ↦
  let h1 : Decidable (∀ e ∈ Δ, e.1 < e.2) := inferInstance
  let h2 : Decidable (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := inferInstance
  let h3 : Decidable (∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ,
      ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) := inferInstance
  @decidable_of_iff _ _ isNonCrossingMatching_iff.symm
    (@instDecidableAnd _ _ h1 (@instDecidableAnd _ _ h2 h3))

/-- Every non-crossing matching on `Fin n` is a `1`-subgraph of `Combinatorics.decPerm n`. -/
theorem IsNonCrossingMatching.isOneSubgraph_decPerm {n : ℕ} {Δ : Finset (Fin n × Fin n)}
    (hΔ : IsNonCrossingMatching Δ) :
    IsOneSubgraph (Combinatorics.decPerm n) Δ := by
  rw [isOneSubgraph_iff]
  refine ⟨fun e he ↦ mem_invSet_decPerm.mpr (hΔ.1 e he), fun i ↦ ?_⟩
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  by_contra hne
  exact (hΔ.2.1 e₁ he₁.1 e₂ he₂.1 hne).2.2.2 (he₁.2.trans he₂.2.symm)

/-- The preimage of a non-crossing matching along a strictly monotone map `Fin m → Fin n` is
again a non-crossing matching. -/
theorem isNonCrossingMatching_preimage {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) {Δ : Finset (Fin n × Fin n)} (hΔ : IsNonCrossingMatching Δ) :
    IsNonCrossingMatching (Finset.univ.filter fun e : Fin m × Fin m ↦ (f e.1, f e.2) ∈ Δ) := by
  rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, fun e₁ h₁ e₂ h₂ hcross ↦ ?_⟩
  · have hmem := (Finset.mem_filter.mp he).2
    exact hf.lt_iff_lt.mp (hΔ.1 _ hmem)
  · have hm1 := (Finset.mem_filter.mp h₁).2
    have hm2 := (Finset.mem_filter.mp h₂).2
    have hfne : (f e₁.1, f e₁.2) ≠ (f e₂.1, f e₂.2) := by
      intro heq
      apply hne
      exact Prod.ext (hf.injective (congrArg Prod.fst heq)) (hf.injective (congrArg Prod.snd heq))
    have hd := hΔ.2.1 _ hm1 _ hm2 hfne
    exact ⟨fun h ↦ hd.1 (congrArg f h), fun h ↦ hd.2.1 (congrArg f h),
      fun h ↦ hd.2.2.1 (congrArg f h), fun h ↦ hd.2.2.2 (congrArg f h)⟩
  · have hm1 := (Finset.mem_filter.mp h₁).2
    have hm2 := (Finset.mem_filter.mp h₂).2
    exact hΔ.2.2 _ hm1 _ hm2 ⟨hf hcross.1, hf hcross.2.1, hf hcross.2.2⟩

/-- The finite set `NC_n` of all non-crossing matchings on `Fin n`. -/
def nonCrossingMatchings (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (oneSubgraphs (Combinatorics.decPerm n)).filter IsNonCrossingMatching

/-- Definitional unfolding of `nonCrossingMatchings`. -/
theorem nonCrossingMatchings_def (n : ℕ) :
    nonCrossingMatchings n =
      (oneSubgraphs (Combinatorics.decPerm n)).filter IsNonCrossingMatching := by
  rfl

/-- Membership characterization for `nonCrossingMatchings`. -/
@[simp]
theorem mem_nonCrossingMatchings {n : ℕ} {Δ : Finset (Fin n × Fin n)} :
    Δ ∈ nonCrossingMatchings n ↔ IsNonCrossingMatching Δ := by
  simp only [nonCrossingMatchings, Finset.mem_filter, mem_oneSubgraphs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isOneSubgraph_decPerm, h⟩⟩

/-! ### Bijection with Motzkin paths and Motzkin enumeration -/

/-- The Motzkin step assigned to vertex `i` in an arc diagram `Δ`: `.up` if `i` is the left
endpoint of an arc, `.down` if `i` is the right endpoint of an arc, and `.level` if isolated. -/
def nonCrossingStep {n : ℕ} (Δ : Finset (Fin n × Fin n)) (i : Fin n) :
    Combinatorics.MotzkinStep :=
  if ∃ j : Fin n, (i, j) ∈ Δ then .up
  else if ∃ j : Fin n, (j, i) ∈ Δ then .down
  else .level

/-- Definitional unfolding of `nonCrossingStep`. -/
theorem nonCrossingStep_def {n : ℕ} (Δ : Finset (Fin n × Fin n)) (i : Fin n) :
    nonCrossingStep Δ i =
      (if ∃ j : Fin n, (i, j) ∈ Δ then .up
      else if ∃ j : Fin n, (j, i) ∈ Δ then .down
      else .level) := by
  rfl

private theorem nonCrossingStep_eq_up {n : ℕ} {Δ : Finset (Fin n × Fin n)} {i j : Fin n}
    (h : (i, j) ∈ Δ) :
    nonCrossingStep Δ i = .up := by
  rw [nonCrossingStep_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨j, h⟩ hn)]

private theorem nonCrossingStep_eq_down {n : ℕ} {Δ : Finset (Fin n × Fin n)}
    (hΔ : IsNonCrossingMatching Δ) {j i : Fin n} (h : (j, i) ∈ Δ) :
    nonCrossingStep Δ i = .down := by
  have hno_up : ¬ ∃ k : Fin n, (i, k) ∈ Δ := by
    rintro ⟨k, hk⟩
    have hlt1 : j < i := hΔ.1 (j, i) h
    have hne : (j, i) ≠ (i, k) := fun heq ↦ ne_of_lt hlt1 (congrArg Prod.fst heq)
    exact (hΔ.2.1 (j, i) h (i, k) hk hne).2.2.1 rfl
  rw [nonCrossingStep_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hno_up),
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨j, h⟩ hn)]

private theorem nonCrossingStep_eq_level {n : ℕ} {Δ : Finset (Fin n × Fin n)} {i : Fin n}
    (h1 : ∀ j : Fin n, (i, j) ∉ Δ) (h2 : ∀ j : Fin n, (j, i) ∉ Δ) :
    nonCrossingStep Δ i = .level := by
  have hn1 : ¬ ∃ j : Fin n, (i, j) ∈ Δ := fun ⟨j, hj⟩ ↦ h1 j hj
  have hn2 : ¬ ∃ j : Fin n, (j, i) ∈ Δ := fun ⟨j, hj⟩ ↦ h2 j hj
  rw [nonCrossingStep_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hn1),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' hn2)]

private def ncInnerEmb {n : ℕ} (k : Fin n) : Fin k.1 → Fin (n + 1) :=
  fun x ↦ ⟨x.1 + 1, by have := x.2; have := k.2; omega⟩

private def ncOuterEmb {n : ℕ} (k : Fin n) : Fin (n - 1 - k.1) → Fin (n + 1) :=
  fun x ↦ ⟨k.1 + 2 + x.1, by have := x.2; have := k.2; omega⟩

private theorem ncInnerEmb_strictMono {n : ℕ} (k : Fin n) : StrictMono (ncInnerEmb k) :=
  fun _ _ h ↦ Nat.add_lt_add_right h 1

private theorem ncOuterEmb_strictMono {n : ℕ} (k : Fin n) : StrictMono (ncOuterEmb k) :=
  fun _ _ h ↦ Nat.add_lt_add_left h (k.1 + 2)

private theorem isNonCrossingMatching_image {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) {Δ : Finset (Fin m × Fin m)} (hΔ : IsNonCrossingMatching Δ) :
    IsNonCrossingMatching (Δ.image (Prod.map f f)) := by
  rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, fun e₁ h₁ e₂ h₂ hcross ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact hf (hΔ.1 e' he')
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₂
    have hab : a ≠ b := fun h ↦ hne (congrArg (Prod.map f f) h)
    have hd := hΔ.2.1 a ha b hb hab
    exact ⟨fun h ↦ hd.1 (hf.injective h), fun h ↦ hd.2.1 (hf.injective h),
      fun h ↦ hd.2.2.1 (hf.injective h), fun h ↦ hd.2.2.2 (hf.injective h)⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₂
    exact hΔ.2.2 a ha b hb
      ⟨hf.lt_iff_lt.mp hcross.1, hf.lt_iff_lt.mp hcross.2.1, hf.lt_iff_lt.mp hcross.2.2⟩

private theorem isNonCrossingMatching_firstReturn_inr {n : ℕ} (k : Fin n)
    {Δ₁ : Finset (Fin k.1 × Fin k.1)} {Δ₂ : Finset (Fin (n - 1 - k.1) × Fin (n - 1 - k.1))}
    (h₁ : IsNonCrossingMatching Δ₁) (h₂ : IsNonCrossingMatching Δ₂) :
    IsNonCrossingMatching
      (insert (0, k.succ)
        (Δ₁.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
          Δ₂.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))) := by
  set I := Δ₁.image (Prod.map (ncInnerEmb k) (ncInnerEmb k))
  set O := Δ₂.image (Prod.map (ncOuterEmb k) (ncOuterEmb k))
  have hI : IsNonCrossingMatching I := isNonCrossingMatching_image (ncInnerEmb_strictMono k) h₁
  have hO : IsNonCrossingMatching O := isNonCrossingMatching_image (ncOuterEmb_strictMono k) h₂
  have hI_rng : ∀ e ∈ I, 1 ≤ e.1.1 ∧ e.2.1 ≤ k.1 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨by simp [ncInnerEmb], by simp [ncInnerEmb]⟩
  have hO_rng : ∀ e ∈ O, k.1 + 2 ≤ e.1.1 ∧ e.2.1 ≤ n := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    have := a.2.2; have := k.2
    exact ⟨by simp [ncOuterEmb], by simp [ncOuterEmb]; omega⟩
  rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁e e₂ h₂e hne ↦ ?_, fun e₁ h₁e e₂ h₂e hcross ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h | h
    · exact Fin.succ_pos k
    · exact hI.1 e h
    · exact hO.1 e h
  · simp only [Finset.mem_insert, Finset.mem_union] at h₁e h₂e
    rcases h₁e with rfl | h1 | h1 <;> rcases h₂e with rfl | h2 | h2
    · exact absurd rfl hne
    · have r2 := hI_rng e₂ h2; have hlt2 : e₂.1.1 < e₂.2.1 := hI.1 e₂ h2
      refine ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega⟩
    · have r2 := hO_rng e₂ h2; have hlt2 : e₂.1.1 < e₂.2.1 := hO.1 e₂ h2
      refine ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega⟩
    · have r1 := hI_rng e₁ h1; have hlt1 : e₁.1.1 < e₁.2.1 := hI.1 e₁ h1
      refine ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega⟩
    · exact hI.2.1 e₁ h1 e₂ h2 hne
    · have r1 := hI_rng e₁ h1; have r2 := hO_rng e₂ h2
      have hlt1 : e₁.1.1 < e₁.2.1 := hI.1 e₁ h1
      have hlt2 : e₂.1.1 < e₂.2.1 := hO.1 e₂ h2
      refine ⟨by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega⟩
    · have r1 := hO_rng e₁ h1; have hlt1 : e₁.1.1 < e₁.2.1 := hO.1 e₁ h1
      refine ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
        by intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega⟩
    · have r1 := hO_rng e₁ h1; have r2 := hI_rng e₂ h2
      have hlt1 : e₁.1.1 < e₁.2.1 := hO.1 e₁ h1
      have hlt2 : e₂.1.1 < e₂.2.1 := hI.1 e₂ h2
      refine ⟨by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega,
        by intro h; have := congrArg Fin.val h; omega⟩
    · exact hO.2.1 e₁ h1 e₂ h2 hne
  · simp only [Finset.mem_insert, Finset.mem_union] at h₁e h₂e
    rcases h₁e with rfl | h1 | h1 <;> rcases h₂e with rfl | h2 | h2
    · exact lt_irrefl _ hcross.1
    · have r2 := hI_rng e₂ h2
      have hc3 : (k.succ).1 < e₂.2.1 := hcross.2.2
      simp only [Fin.val_succ] at hc3; omega
    · have r2 := hO_rng e₂ h2
      have hc2 : e₂.1.1 < (k.succ).1 := hcross.2.1
      simp only [Fin.val_succ] at hc2; omega
    · have hc1 : e₁.1.1 < (0 : Fin (n + 1)).1 := hcross.1
      simp only [Fin.val_zero] at hc1; omega
    · exact hI.2.2 e₁ h1 e₂ h2 hcross
    · have r1 := hI_rng e₁ h1; have r2 := hO_rng e₂ h2
      have hc2 : e₂.1.1 < e₁.2.1 := hcross.2.1; omega
    · have hc1 : e₁.1.1 < (0 : Fin (n + 1)).1 := hcross.1
      simp only [Fin.val_zero] at hc1; omega
    · have r1 := hO_rng e₁ h1; have r2 := hI_rng e₂ h2
      have hc1 : e₁.1.1 < e₂.1.1 := hcross.1
      have hlt2 : e₂.1.1 < e₂.2.1 := hI.1 e₂ h2; omega
    · exact hO.2.2 e₁ h1 e₂ h2 hcross

private def nonCrossingFirstReturnEquiv (n : ℕ) :
    nonCrossingMatchings (n + 1) ≃
      nonCrossingMatchings n ⊕
        Σ k : Fin n, nonCrossingMatchings k.1 × nonCrossingMatchings (n - 1 - k.1) where
  toFun Δ :=
    let S := Finset.univ.filter fun k : Fin n ↦ (0, k.succ) ∈ Δ.1
    if h : S.Nonempty then
      let k := S.min' h
      Sum.inr ⟨k,
        ⟨Finset.univ.filter fun e : Fin k.1 × Fin k.1 ↦
            (ncInnerEmb k e.1, ncInnerEmb k e.2) ∈ Δ.1,
          mem_nonCrossingMatchings.mpr
            (isNonCrossingMatching_preimage (ncInnerEmb_strictMono k)
              (mem_nonCrossingMatchings.mp Δ.2))⟩,
        ⟨Finset.univ.filter fun e : Fin (n - 1 - k.1) × Fin (n - 1 - k.1) ↦
            (ncOuterEmb k e.1, ncOuterEmb k e.2) ∈ Δ.1,
          mem_nonCrossingMatchings.mpr
            (isNonCrossingMatching_preimage (ncOuterEmb_strictMono k)
              (mem_nonCrossingMatchings.mp Δ.2))⟩⟩
    else
      Sum.inl ⟨Finset.univ.filter fun e : Fin n × Fin n ↦ (e.1.succ, e.2.succ) ∈ Δ.1,
        mem_nonCrossingMatchings.mpr
          (isNonCrossingMatching_preimage Fin.strictMono_succ (mem_nonCrossingMatchings.mp Δ.2))⟩
  invFun x := match x with
    | Sum.inl Δ' =>
      ⟨Δ'.1.image (Prod.map Fin.succ Fin.succ),
        mem_nonCrossingMatchings.mpr
          (isNonCrossingMatching_image Fin.strictMono_succ (mem_nonCrossingMatchings.mp Δ'.2))⟩
    | Sum.inr ⟨k, Δ₁, Δ₂⟩ =>
      ⟨insert (0, k.succ)
        (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
          Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k))),
        mem_nonCrossingMatchings.mpr (isNonCrossingMatching_firstReturn_inr k
          (mem_nonCrossingMatchings.mp Δ₁.2) (mem_nonCrossingMatchings.mp Δ₂.2))⟩
  left_inv Δ := by
    have hΔ : IsNonCrossingMatching Δ.1 := mem_nonCrossingMatchings.mp Δ.2
    dsimp only
    split_ifs with h
    · set k := (Finset.univ.filter fun k : Fin n ↦ (0, k.succ) ∈ Δ.1).min' h
      have hk : (0, k.succ) ∈ Δ.1 := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      apply Subtype.ext
      ext ⟨a, b⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨⟨u, v⟩, huv, h1, h2⟩ | ⟨⟨u, v⟩, huv, h1, h2⟩)
        · exact hk
        · rwa [← h1, ← h2]
        · rwa [← h1, ← h2]
      · intro hab
        by_cases heq : (a, b) = (0, k.succ)
        · exact Or.inl (Prod.mk.inj heq)
        · have hdisj := hΔ.2.1 (0, k.succ) hk (a, b) hab (Ne.symm heq)
          have haltb : a < b := hΔ.1 (a, b) hab
          have ha0 : 0 < a.1 := Nat.pos_of_ne_zero (fun h0 ↦ hdisj.1 (Fin.ext h0.symm))
          have hne_ak : a.1 ≠ k.1 + 1 := fun h0 ↦ hdisj.2.2.1 (Fin.ext h0.symm)
          have hne_bk : b.1 ≠ k.1 + 1 := fun h0 ↦ hdisj.2.2.2 (Fin.ext h0.symm)
          by_cases hbk : b.1 < k.1 + 1
          · refine Or.inr (Or.inl ⟨(⟨a.1 - 1, by omega⟩, ⟨b.1 - 1, by omega⟩), ?_, ?_, ?_⟩)
            · have ha' : ncInnerEmb k ⟨a.1 - 1, by omega⟩ = a :=
                Fin.ext (by simp [ncInnerEmb]; omega)
              have hb' : ncInnerEmb k ⟨b.1 - 1, by omega⟩ = b :=
                Fin.ext (by simp [ncInnerEmb]; omega)
              rwa [ha', hb']
            · exact Fin.ext (by simp [ncInnerEmb]; omega)
            · exact Fin.ext (by simp [ncInnerEmb]; omega)
          · have hkb : k.1 + 1 < b.1 := by omega
            have hka : k.1 + 1 < a.1 := by
              by_contra hle
              have hak : a.1 < k.1 + 1 := by omega
              exact hΔ.2.2 (0, k.succ) hk (a, b) hab ⟨ha0, hak, hkb⟩
            refine Or.inr (Or.inr
              ⟨(⟨a.1 - (k.1 + 2), by have := a.2; omega⟩,
                ⟨b.1 - (k.1 + 2), by have := b.2; omega⟩), ?_, ?_, ?_⟩)
            · have ha' : ncOuterEmb k ⟨a.1 - (k.1 + 2), by have := a.2; omega⟩ = a :=
                Fin.ext (by simp [ncOuterEmb]; omega)
              have hb' : ncOuterEmb k ⟨b.1 - (k.1 + 2), by have := b.2; omega⟩ = b :=
                Fin.ext (by simp [ncOuterEmb]; omega)
              rwa [ha', hb']
            · exact Fin.ext (by simp [ncOuterEmb]; omega)
            · exact Fin.ext (by simp [ncOuterEmb]; omega)
    · apply Subtype.ext
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.ext_iff, Prod.map_fst, Prod.map_snd]
      constructor
      · rintro ⟨⟨u, v⟩, huv, h1, h2⟩
        rwa [← h1, ← h2]
      · intro hab
        have haltb : a < b := hΔ.1 (a, b) hab
        have ha0 : a ≠ 0 := by
          intro h0
          subst h0
          obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt haltb)
          exact h ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
        obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero ha0
        obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_trans (Fin.succ_pos a') haltb))
        exact ⟨(a', b'), hab, rfl, rfl⟩
  right_inv x := by
    cases x with
    | inl Δ' =>
      dsimp only
      have hemp : ¬ (Finset.univ.filter fun k : Fin n ↦
          (0, k.succ) ∈ Δ'.1.image (Prod.map Fin.succ Fin.succ)).Nonempty := by
        rintro ⟨k, hk⟩
        obtain ⟨⟨u, _⟩, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).2
        exact Fin.succ_ne_zero u (congrArg Prod.fst heq)
      rw [dite_eq_right hemp]
      congr 1
      apply Subtype.ext
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.ext_iff, Prod.map_fst, Prod.map_snd, Fin.succ_inj]
      exact ⟨fun ⟨e, he, h1, h2⟩ ↦ (Prod.ext (y := (u, v)) h1 h2) ▸ he,
        fun h ↦ ⟨(u, v), h, rfl, rfl⟩⟩
    | inr s =>
      rcases s with ⟨k, Δ₁, Δ₂⟩
      dsimp only
      set E := insert (0, k.succ)
        (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
          Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))
      have hkE : (0, k.succ) ∈ E := Finset.mem_insert_self _ _
      have hne : (Finset.univ.filter fun k' : Fin n ↦ (0, k'.succ) ∈ E).Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkE⟩⟩
      rw [dite_eq_left hne]
      have hmin_eq : (Finset.univ.filter fun k' : Fin n ↦ (0, k'.succ) ∈ E).min' hne = k := by
        set m := (Finset.univ.filter fun k' : Fin n ↦ (0, k'.succ) ∈ E).min' hne
        have hmem : (0, m.succ) ∈ E := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨e, _, h, _⟩ | ⟨e, _, h, _⟩
        · exact Fin.succ_injective _ h
        · have := congrArg Fin.val h; simp [ncInnerEmb] at this
        · have := congrArg Fin.val h; simp [ncOuterEmb] at this
      congr 1
      refine Sigma.ext hmin_eq ?_
      have hcast : ∀ (k' : Fin n) (hk' : k' = k),
          (⟨⟨Finset.univ.filter fun e : Fin k'.1 × Fin k'.1 ↦
              (ncInnerEmb k' e.1, ncInnerEmb k' e.2) ∈ E,
            mem_nonCrossingMatchings.mpr (isNonCrossingMatching_preimage (ncInnerEmb_strictMono k')
              (isNonCrossingMatching_firstReturn_inr k
                (mem_nonCrossingMatchings.mp Δ₁.2) (mem_nonCrossingMatchings.mp Δ₂.2)))⟩,
           ⟨Finset.univ.filter fun e : Fin (n - 1 - k'.1) × Fin (n - 1 - k'.1) ↦
              (ncOuterEmb k' e.1, ncOuterEmb k' e.2) ∈ E,
            mem_nonCrossingMatchings.mpr (isNonCrossingMatching_preimage (ncOuterEmb_strictMono k')
              (isNonCrossingMatching_firstReturn_inr k
                (mem_nonCrossingMatchings.mp Δ₁.2) (mem_nonCrossingMatchings.mp Δ₂.2)))⟩⟩ :
            nonCrossingMatchings k'.1 × nonCrossingMatchings (n - 1 - k'.1)) ≍
          (Δ₁, Δ₂) := by
        intro k' hk'
        subst hk'
        rw [heq_iff_eq]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext ⟨u, v⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_union, Finset.mem_image, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
          constructor
          · rintro (⟨h, _⟩ | ⟨e, he, h1, h2⟩ | ⟨e, _, h1, _⟩)
            · have := congrArg Fin.val h; simp [ncInnerEmb] at this
            · exact (Prod.ext (y := (u, v)) ((ncInnerEmb_strictMono k').injective h1)
                ((ncInnerEmb_strictMono k').injective h2)) ▸ he
            · have := congrArg Fin.val h1; simp [ncInnerEmb, ncOuterEmb] at this
              have := u.2; omega
          · intro h
            exact Or.inr (Or.inl ⟨(u, v), h, rfl, rfl⟩)
        · ext ⟨u, v⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_union, Finset.mem_image, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
          constructor
          · rintro (⟨h, _⟩ | ⟨e, _, h1, _⟩ | ⟨e, he, h1, h2⟩)
            · have := congrArg Fin.val h; simp [ncOuterEmb] at this
            · have := congrArg Fin.val h1; simp [ncInnerEmb, ncOuterEmb] at this
              have := e.1.2; omega
            · exact (Prod.ext (y := (u, v)) ((ncOuterEmb_strictMono k').injective h1)
                ((ncOuterEmb_strictMono k').injective h2)) ▸ he
          · intro h
            exact Or.inr (Or.inr ⟨(u, v), h, rfl, rfl⟩)
      exact hcast _ hmin_eq

/-- Explicit recursive bijection between non-crossing matchings `nonCrossingMatchings n` and
Motzkin excursions `Combinatorics.MotzkinPath n 0 0`. -/
def nonCrossingEquivMotzkinPath :
    (n : ℕ) → nonCrossingMatchings n ≃ Combinatorics.MotzkinPath n 0 0
  | 0 =>
    { toFun := fun _ ↦ .nil 0
      invFun := fun _ ↦ ⟨∅, mem_nonCrossingMatchings.mpr (by decide)⟩
      left_inv := fun Δ ↦ Subtype.ext (by
        ext ⟨a, _⟩
        exact Fin.elim0 a)
      right_inv := fun ω ↦ by
        cases ω
        rfl }
  | n + 1 =>
    (nonCrossingFirstReturnEquiv n).trans
      ((Equiv.sumCongr
        (nonCrossingEquivMotzkinPath n)
        (Equiv.sigmaCongrRight fun k : Fin n ↦
          Equiv.prodCongr
            (nonCrossingEquivMotzkinPath k.1)
            (nonCrossingEquivMotzkinPath (n - 1 - k.1)))).trans
        (Combinatorics.motzkinFirstReturnEquiv n).symm)
termination_by n => n
decreasing_by
  all_goals omega

/-- The bijection `nonCrossingEquivMotzkinPath` sends each vertex `i : Fin n` of a non-crossing
matching `Δ` to its step classification `nonCrossingStep Δ.1 i`. -/
theorem nonCrossingEquivMotzkinPath_step :
    ∀ (n : ℕ) (Δ : nonCrossingMatchings n) (i : Fin n),
      (nonCrossingEquivMotzkinPath n Δ).step i = nonCrossingStep Δ.1 i
  | 0, _, i => Fin.elim0 i
  | n + 1, Δ, i => by
    have hΔ : IsNonCrossingMatching Δ.1 := mem_nonCrossingMatchings.mp Δ.2
    rw [nonCrossingEquivMotzkinPath]
    dsimp only [Equiv.trans_apply]
    cases hfr : nonCrossingFirstReturnEquiv n Δ with
    | inl Δ' =>
      have hΔ_eq : Δ.1 = Δ'.1.image (Prod.map Fin.succ Fin.succ) := by
        have h := congrArg (fun x ↦ ((nonCrossingFirstReturnEquiv n).symm x).1) hfr
        rw [Equiv.symm_apply_apply] at h
        exact h
      simp only [Equiv.sumCongr_apply, Sum.map_inl]
      rw [Combinatorics.motzkinFirstReturnEquiv_symm_inl]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · rw [Combinatorics.MotzkinPath.step_cons_zero]
        symm
        apply nonCrossingStep_eq_level
        · intro j hj
          rw [hΔ_eq] at hj
          obtain ⟨⟨u, _⟩, _, heq⟩ := Finset.mem_image.mp hj
          exact Fin.succ_ne_zero u (congrArg Prod.fst heq)
        · intro j hj
          exact Nat.not_lt_zero j.1 (hΔ.1 (j, 0) hj)
      · rw [Combinatorics.MotzkinPath.step_cons_succ,
          nonCrossingEquivMotzkinPath_step n Δ' i']
        rw [nonCrossingStep_def, nonCrossingStep_def, hΔ_eq]
        have hup : (∃ j : Fin n, (i', j) ∈ Δ'.1) ↔
            (∃ j : Fin (n + 1), (i'.succ, j) ∈ Δ'.1.image (Prod.map Fin.succ Fin.succ)) := by
          constructor
          · rintro ⟨j, hj⟩
            exact ⟨j.succ, Finset.mem_image.mpr ⟨(i', j), hj, rfl⟩⟩
          · rintro ⟨j, hj⟩
            obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hj
            rw [Fin.succ_injective _ (congrArg Prod.fst heq)] at huv
            exact ⟨v, huv⟩
        have hdn : (∃ j : Fin n, (j, i') ∈ Δ'.1) ↔
            (∃ j : Fin (n + 1), (j, i'.succ) ∈ Δ'.1.image (Prod.map Fin.succ Fin.succ)) := by
          constructor
          · rintro ⟨j, hj⟩
            exact ⟨j.succ, Finset.mem_image.mpr ⟨(j, i'), hj, rfl⟩⟩
          · rintro ⟨j, hj⟩
            obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hj
            rw [Fin.succ_injective _ (congrArg Prod.snd heq)] at huv
            exact ⟨u, huv⟩
        simp only [hup, hdn]
    | inr s =>
      rcases s with ⟨k, Δ₁, Δ₂⟩
      have hΔ_eq : Δ.1 = insert (0, k.succ)
          (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
            Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k))) := by
        have h := congrArg (fun x ↦ ((nonCrossingFirstReturnEquiv n).symm x).1) hfr
        rw [Equiv.symm_apply_apply] at h
        exact h
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaCongrRight_apply]
      rw [Combinatorics.motzkinFirstReturnEquiv_symm_inr, Combinatorics.MotzkinPath.step_cast]
      simp only [Equiv.prodCongr_apply, Prod.map_apply]
      have h0k : (0, k.succ) ∈ Δ.1 := by rw [hΔ_eq]; exact Finset.mem_insert_self _ _
      by_cases hi0 : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi0
        subst hieq
        rw [show Fin.cast _ (0 : Fin (n + 1)) =
            Fin.castAdd (n - 1 - k.1) (0 : Fin (k.1 + 2)) from Fin.ext rfl,
          Combinatorics.MotzkinPath.step_append_left,
          Combinatorics.MotzkinPath.step_elevate_zero,
          nonCrossingStep_eq_up h0k]
      · by_cases hik : i.1 < k.1 + 1
        · let i₁ : Fin k.1 := ⟨i.1 - 1, by omega⟩
          have hi_emb : ncInnerEmb k i₁ = i := Fin.ext (by simp [ncInnerEmb, i₁]; omega)
          rw [show Fin.cast _ i = Fin.castAdd (n - 1 - k.1) i₁.castSucc.succ from
              Fin.ext (by simp [i₁]; omega),
            Combinatorics.MotzkinPath.step_append_left,
            Combinatorics.MotzkinPath.step_elevate_succ_castSucc,
            nonCrossingEquivMotzkinPath_step k.1 Δ₁ i₁]
          rw [nonCrossingStep_def, nonCrossingStep_def, ← hi_emb, hΔ_eq]
          have hup : (∃ j : Fin k.1, (i₁, j) ∈ Δ₁.1) ↔
              (∃ j : Fin (n + 1), (ncInnerEmb k i₁, j) ∈
                insert (0, k.succ)
                  (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
                    Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))) := by
            constructor
            · rintro ⟨j, hj⟩
              exact ⟨ncInnerEmb k j, Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i₁, j), hj, rfl⟩))⟩
            · rintro ⟨j, hj⟩
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hj
              rcases hj with ⟨h1, _⟩ | ⟨⟨u, v⟩, huv, h1, _⟩ | ⟨⟨u, _⟩, _, h1, _⟩
              · have := congrArg Fin.val h1; simp [ncInnerEmb] at this
              · dsimp only at h1
                rw [(ncInnerEmb_strictMono k).injective h1] at huv
                exact ⟨v, huv⟩
              · have := congrArg Fin.val h1; simp [ncInnerEmb, ncOuterEmb] at this
                have := i₁.2; omega
          have hdn : (∃ j : Fin k.1, (j, i₁) ∈ Δ₁.1) ↔
              (∃ j : Fin (n + 1), (j, ncInnerEmb k i₁) ∈
                insert (0, k.succ)
                  (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
                    Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))) := by
            constructor
            · rintro ⟨j, hj⟩
              exact ⟨ncInnerEmb k j, Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, i₁), hj, rfl⟩))⟩
            · rintro ⟨j, hj⟩
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hj
              rcases hj with ⟨_, h2⟩ | ⟨⟨u, v⟩, huv, _, h2⟩ | ⟨⟨_, v⟩, _, _, h2⟩
              · have := congrArg Fin.val h2; simp [ncInnerEmb] at this
                have := i₁.2; omega
              · dsimp only at h2
                rw [(ncInnerEmb_strictMono k).injective h2] at huv
                exact ⟨u, huv⟩
              · have := congrArg Fin.val h2; simp [ncInnerEmb, ncOuterEmb] at this
                have := i₁.2; omega
          simp only [hup, hdn]
        · by_cases hieq : i.1 = k.1 + 1
          · have hik' : i = k.succ := Fin.ext hieq
            subst hik'
            rw [show Fin.cast _ k.succ =
                Fin.castAdd (n - 1 - k.1) (Fin.last (k.1 + 1)) from Fin.ext (by simp),
              Combinatorics.MotzkinPath.step_append_left,
              Combinatorics.MotzkinPath.step_elevate_last,
              nonCrossingStep_eq_down hΔ h0k]
          · let i₂ : Fin (n - 1 - k.1) := ⟨i.1 - (k.1 + 2), by have := i.2; omega⟩
            have hi_emb : ncOuterEmb k i₂ = i := Fin.ext (by simp [ncOuterEmb, i₂]; omega)
            rw [show Fin.cast _ i = Fin.natAdd (k.1 + 2) i₂ from
                Fin.ext (by simp [i₂]; omega),
              Combinatorics.MotzkinPath.step_append_right,
              nonCrossingEquivMotzkinPath_step (n - 1 - k.1) Δ₂ i₂]
            rw [nonCrossingStep_def, nonCrossingStep_def, ← hi_emb, hΔ_eq]
            have hup : (∃ j : Fin (n - 1 - k.1), (i₂, j) ∈ Δ₂.1) ↔
                (∃ j : Fin (n + 1), (ncOuterEmb k i₂, j) ∈
                  insert (0, k.succ)
                    (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
                      Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))) := by
              constructor
              · rintro ⟨j, hj⟩
                exact ⟨ncOuterEmb k j, Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i₂, j), hj, rfl⟩))⟩
              · rintro ⟨j, hj⟩
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hj
                rcases hj with ⟨h1, _⟩ | ⟨⟨u, _⟩, _, h1, _⟩ | ⟨⟨u, v⟩, huv, h1, _⟩
                · have := congrArg Fin.val h1; simp [ncOuterEmb] at this
                · have := congrArg Fin.val h1; simp [ncInnerEmb, ncOuterEmb] at this
                  have := u.2; omega
                · dsimp only at h1
                  rw [(ncOuterEmb_strictMono k).injective h1] at huv
                  exact ⟨v, huv⟩
            have hdn : (∃ j : Fin (n - 1 - k.1), (j, i₂) ∈ Δ₂.1) ↔
                (∃ j : Fin (n + 1), (j, ncOuterEmb k i₂) ∈
                  insert (0, k.succ)
                    (Δ₁.1.image (Prod.map (ncInnerEmb k) (ncInnerEmb k)) ∪
                      Δ₂.1.image (Prod.map (ncOuterEmb k) (ncOuterEmb k)))) := by
              constructor
              · rintro ⟨j, hj⟩
                exact ⟨ncOuterEmb k j, Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i₂), hj, rfl⟩))⟩
              · rintro ⟨j, hj⟩
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Prod.ext_iff, Prod.map_fst, Prod.map_snd] at hj
                rcases hj with ⟨_, h2⟩ | ⟨⟨_, v⟩, _, _, h2⟩ | ⟨⟨u, v⟩, huv, _, h2⟩
                · have := congrArg Fin.val h2; simp [ncOuterEmb] at this; omega
                · have := congrArg Fin.val h2; simp [ncInnerEmb, ncOuterEmb] at this
                  have := v.2; omega
                · dsimp only at h2
                  rw [(ncOuterEmb_strictMono k).injective h2] at huv
                  exact ⟨u, huv⟩
            simp only [hup, hdn]
termination_by n => n
decreasing_by
  all_goals omega

/-- The number of non-crossing matchings on `Fin n` is the `n`-th Motzkin number. -/
theorem card_nonCrossingMatchings (n : ℕ) :
    (nonCrossingMatchings n).card = Nat.motzkin n := by
  rw [← Fintype.card_coe (nonCrossingMatchings n),
    Fintype.card_congr (nonCrossingEquivMotzkinPath n), Combinatorics.card_motzkinPath_zero]

end Papers.arxiv_2309_11788
